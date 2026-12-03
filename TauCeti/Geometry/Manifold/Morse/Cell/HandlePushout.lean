/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.AlgebraicTopology.Disk.Handle
public import TauCeti.Geometry.Manifold.Morse.Cell.Attachment
public import TauCeti.Geometry.Manifold.Morse.Cell.Comparison
public import TauCeti.Topology.Category.TopCat.Pushout
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import TauCeti.Topology.Constructions.SumProd

/-!
# Handle attachment across a critical level as a pushout

Let `f` be a smooth function on a boundaryless manifold of dimension `n`, and let `c` be a value
whose band `f⁻¹[c - ε, c + ε]` is compact and whose critical points in that band are the centres
of normal-form charts `ψ i` of index `k i`. Milnor's handle attachment theorem
(`TauCeti.exists_diffeomorph_sublevel_eq_union_handles`) carries the upper sublevel
`M_{c+ε} = {f ≤ c + ε}` by a diffeomorphism of `M` onto the lower sublevel `M_{c-ε}` together with
one handle in each chart, meeting `M_{c-ε}` in its attaching region.

This file repackages that union as the topological handle adjunction. With the closed unit discs
`𝔻 m = TopCat.disk m` and their boundary spheres `∂𝔻 m`, the square

```
∐ᵢ ∂𝔻 (k i) × 𝔻 (n - k i) ──α──> M_{c-ε}
          │                          │
          ↓                          ↓
∐ᵢ 𝔻 (k i) × 𝔻 (n - k i)  ──χ──> M_{c+ε}
```

is a pushout in `TopCat`, so `M_{c+ε}` is homeomorphic to `M_{c-ε} ∪_α ⨆ᵢ 𝔻 (k i) × 𝔻 (n - k i)`.
The attaching maps `α i` are closed embeddings with pairwise disjoint images in the level
`f⁻¹(c - ε)`. The square also respects the regular boundary `f⁻¹(c + ε)` of `M_{c+ε}`: it consists
of the tops `𝔻 (k i) × ∂𝔻 (n - k i)` of the handles and of the points of `f⁻¹(c - ε)` off the
attaching regions.

The pushout property comes from the closed cover of `M_{c-ε} ∪ ⋃ᵢ Hᵢ` by the lower sublevel and
the compact handles `Hᵢ` (`CategoryTheory.IsPushout.of_isClosedEmbedding`). Each handle is a
product of closed balls in the coordinates `{j | j < k i}` and `{j | k i ≤ j}` of its chart; these
are reindexed to the standard discs by relabelling the coordinates
(`LinearIsometryEquiv.closedBallHomeomorphDisk`).

At a critical point of index `0`, such as a local minimum, the attaching region `∂𝔻 0 × 𝔻 n` of
the handle is empty, so the handle is glued to nothing. If every critical point on the level has
index `0`, the pushout is therefore a disjoint union: `M_{c+ε}` is homeomorphic to `M_{c-ε}` with
one disc `𝔻 n` added for each critical point on the level, as a new connected component.

The handle attachment recovers Milnor's cell attachment theorem. The core of the handle
`𝔻 (k i) × 𝔻 (n - k i)` is the disc `𝔻 (k i) × {0}`, which meets the attaching region in the core
sphere `∂𝔻 (k i) × {0}`, and a handle attachment deformation retracts onto the attachment of its
cores (`CategoryTheory.IsPushout.exists_coreAttachment_deformation`). So `M_{c+ε}` is homotopy
equivalent, relative to the image of `M_{c-ε}`, to `M_{c-ε}` with one cell of dimension `k i`
attached along each core sphere `s ↦ α i (s, 0)`. These attaching spheres are embedded in the level
`f⁻¹(c - ε)`, pairwise disjoint, and each extends to the embedding `α i` of
`∂𝔻 (k i) × 𝔻 (n - k i)` into that level. The core sphere `s ↦ α i (s, 0)` is the attaching map
`s ↦ ψ i⁻¹(√ε • (s, 0))` of the cell of the chart `ψ i`
(`OpenPartialHomeomorph.morseAttachingMap`): the handle homeomorphism divides the chart coordinates
of the core by `√ε`. So the cores are attached exactly as in Milnor's cell attachment
`TauCeti.morseCellAttachment` of the charts, and the handle attachment recovers it up to homotopy
equivalence relative to the lower sublevel.

## Main results

* `TauCeti.exists_isPushout_sublevel_handles`: for normal-form charts with disjoint sources around
  the critical points of a compact band `f⁻¹[c - ε, c + ε]`, the upper sublevel is the lower one
  with the handles `𝔻 (k i) × 𝔻 (n - k i)` attached, as a pushout in `TopCat`, along attaching
  maps which restrict on the core spheres to the attaching maps of the cells of the charts.
* `TauCeti.IsMorse.exists_isPushout_sublevel_handles`: **Milnor's handle attachment theorem** in
  pushout form, for a Morse function with a compact band around a critical value, with one handle
  of index `λ` at each critical point of index `λ` on the level.
* `TauCeti.IsMorse.exists_homeomorph_pushout_handles`: the same theorem with the named handles
  `TauCeti.TopCat.handle`: `M_{c+ε}` is homeomorphic to the pushout of one closed embedding of the
  disjoint union of the attaching regions into the level `f⁻¹(c - ε)` and of the inclusion
  `TauCeti.TopCat.attachingRegionIncl` of the attaching regions into the handles.
* `TauCeti.IsMorse.exists_isPushout_sublevel_handle`: the theorem at a level with a single critical
  point, with a single handle attached.
* `TauCeti.IsMorse.exists_homeomorph_sublevel_sum_of_manifoldMorseIndex_eq_zero`: at a level whose
  critical points all have index `0`, crossing the level adds one disc `𝔻 n` for each of them as a
  new component.
* `TauCeti.IsMorse.exists_coreAttachment_sublevel_deformation`: **Milnor's cell attachment theorem**
  read off the handle attachment: the cores of the handles are attached along the attaching maps
  of normalized Morse charts, and `M_{c+ε}` deformation retracts onto the image of `M_{c-ε}` with
  the cores attached, the image of the comparison map from the Morse cell attachment
  `TauCeti.morseCellAttachment` of the charts.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
* L. Nicolaescu, *An Invitation to Morse Theory*, 2nd ed., Universitext, Springer, 2011,
  Theorem 2.2.3 and Remark 2.2.5 (the handle attachment as a pushout of the attaching regions).
-/

public section

noncomputable section

open Function Set Metric Topology CategoryTheory Limits
open scoped ContDiff Manifold

universe u

namespace TauCeti

section HandlePushout

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type u} {n : ℕ} {f : M → ℝ} {c ε : ℝ}

/-- The pushout form of a handle attachment, from the handles `H i` with their homeomorphisms
`e i` to `𝔻 (k i) × 𝔻 (n - k i)` and a homeomorphism `Φ` of `M` carrying `{f ≤ c + ε}` onto
`{f ≤ c - ε} ∪ ⋃ᵢ H i`. The attaching map of `H i` is the inverse of `e i` on the attaching region
`∂𝔻 (k i) × 𝔻 (n - k i)`. -/
private theorem isPushout_of_handles [Finite ι] [T2Space M] (hfc : Continuous f) (k : ι → ℕ)
    (Φ : M ≃ₜ M) (H : ι → Set M)
    (e : ∀ i, H i ≃ₜ TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i))
    (hH : Pairwise (Disjoint on H)) (hge : ∀ i (x : H i), c - ε ≤ f x)
    (he : ∀ i (x : H i), f x ≤ c - ε ↔
      ‖(((e i x).1 : ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin (k i))) 1)).down :
        EuclideanSpace ℝ (Fin (k i)))‖ = 1)
    (hΦ : ∀ x, Φ x ∈ {x | f x ≤ c - ε} ∪ ⋃ i, H i ↔ f x ≤ c + ε)
    (hΦtop : ∀ x, f x = c + ε ↔
      (∀ i (h : Φ x ∈ H i),
        ‖(((e i ⟨Φ x, h⟩).2 :
          ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin (n - k i))) 1)).down :
            EuclideanSpace ℝ (Fin (n - k i)))‖ = 1) ∧
      (Φ x ∉ ⋃ i, H i → f (Φ x) = c - ε)) :
    ∃ (α : ∀ i, TopCat.of (TopCat.diskBoundary.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶
        TopCat.of {x | f x ≤ c - ε})
      (χ : ∀ i, TopCat.of (TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶
        TopCat.of {x | f x ≤ c + ε})
      (j : TopCat.of {x | f x ≤ c - ε} ⟶ TopCat.of {x | f x ≤ c + ε}),
      IsPushout (Sigma.desc α) (Limits.Sigma.map fun i ↦ TopCat.ofHom
          ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap (ContinuousMap.id _)))
        j (Sigma.desc χ) ∧
      (∀ i, IsClosedEmbedding (α i)) ∧ Pairwise (Disjoint on fun i ↦ range (α i)) ∧
      (∀ i s, f (α i s : M) = c - ε) ∧
      (∀ i w, f (χ i w : M) = c + ε ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (n - k i))) ∧
      (∀ x, (∀ i, x ∉ range (α i)) → (f (j x : M) = c + ε ↔ f (x : M) = c - ε)) ∧
      ∀ i s, (α i s : M) = (e i).symm (TopCat.diskBoundaryInclusion (k i) s.1, s.2) := by
  -- The proof builds the three maps of the square from `e` and `Φ`, checks the hypotheses of
  -- `CategoryTheory.IsPushout.of_isClosedEmbedding` for the closed cover of `{f ≤ c + ε}` by
  -- `Φ⁻¹ {f ≤ c - ε}` and the compact handles `Φ⁻¹ (H i)`, and then reads off the levels.
  -- The attaching region of the handle `H i` is the image of `∂𝔻 (k i) × 𝔻 (n - k i)`.
  have hbd (i : ι) (s : TopCat.diskBoundary.{u} (k i) × TopCat.disk.{u} (n - k i)) :
      f ((e i).symm (TopCat.diskBoundaryInclusion (k i) s.1, s.2) : M) ≤ c - ε := by
    rw [he, Homeomorph.apply_symm_apply, TopCat.coe_diskBoundaryInclusion_apply_down]
    exact mem_sphere_zero_iff_norm.1 s.1.down.property
  have hmem (i : ι) (x : H i) (hx : f x ≤ c - ε) :
      ∃ s : TopCat.diskBoundary.{u} (k i) × TopCat.disk.{u} (n - k i),
        (TopCat.diskBoundaryInclusion (k i) s.1, s.2) = e i x := by
    obtain ⟨s, hs⟩ := (mem_range_diskBoundaryInclusion_iff (e i x).1).2 ((he i x).1 hx)
    exact ⟨(s, (e i x).2), Prod.ext hs rfl⟩
  have hup (y : M) (hy : y ∈ {x | f x ≤ c - ε} ∪ ⋃ i, H i) : f (Φ.symm y) ≤ c + ε :=
    (hΦ _).1 (by rwa [Homeomorph.apply_symm_apply])
  let α (i : ι) : TopCat.of (TopCat.diskBoundary.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶
      TopCat.of {x | f x ≤ c - ε} :=
    TopCat.ofHom ⟨fun s ↦ ⟨(e i).symm (TopCat.diskBoundaryInclusion (k i) s.1, s.2), hbd i s⟩,
      (continuous_subtypeVal.comp ((e i).symm.continuous.comp
        ((TopCat.diskBoundaryInclusion (k i)).hom.continuous.prodMap continuous_id))).subtype_mk _⟩
  let χ (i : ι) : TopCat.of (TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶
      TopCat.of {x | f x ≤ c + ε} :=
    TopCat.ofHom ⟨fun w ↦ ⟨Φ.symm ((e i).symm w),
        hup _ (Or.inr (mem_iUnion.2 ⟨i, ((e i).symm w).property⟩))⟩,
      (Φ.symm.continuous.comp (continuous_subtypeVal.comp (e i).symm.continuous)).subtype_mk _⟩
  let j : TopCat.of {x | f x ≤ c - ε} ⟶ TopCat.of {x | f x ≤ c + ε} :=
    TopCat.ofHom ⟨fun x ↦ ⟨Φ.symm x, hup _ (Or.inl x.property)⟩,
      (Φ.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hα (i : ι) (s) : (α i s : M) = (e i).symm (TopCat.diskBoundaryInclusion (k i) s.1, s.2) :=
    rfl
  have hχ (i : ι) (w) : (χ i w : M) = Φ.symm ((e i).symm w) := rfl
  have hj (x) : (j x : M) = Φ.symm x := rfl
  -- A point of the lower sublevel lying in a handle is in the image of its attaching map.
  have hrange (i : ι) (x : H i) (hx : f x ≤ c - ε) : ∃ s, (α i s : M) = x := by
    obtain ⟨s, hs⟩ := hmem i x hx
    exact ⟨s, by rw [hα, hs, Homeomorph.symm_apply_apply]⟩
  -- The square commutes by construction: both ways round send `s` to `Φ⁻¹ (e i⁻¹ (s.1, s.2))`.
  refine ⟨α, χ, j, IsPushout.of_isClosedEmbedding (fun i ↦ rfl) ?_ (fun i ↦ ?_) ?_ ?_ ?_,
    fun i ↦ ?_, fun i l hil ↦ ?_, fun i s ↦ ?_, fun i w ↦ ?_, fun x hx ↦ ?_, hα⟩
  · -- The lower sublevel is closed, and `Φ⁻¹` carries it homeomorphically into `{f ≤ c + ε}`.
    have hcl (a : ℝ) : IsClosed {x | f x ≤ a} := isClosed_le hfc continuous_const
    rw [← (hcl (c + ε)).isClosedEmbedding_subtypeVal.of_comp_iff]
    exact Φ.symm.isClosedEmbedding.comp (hcl (c - ε)).isClosedEmbedding_subtypeVal
  · -- Each handle map is injective on a compact space.
    refine (χ i).hom.continuous.isClosedEmbedding fun w w' h ↦ (e i).symm.injective ?_
    exact Subtype.ext (Φ.symm.injective (congrArg Subtype.val h))
  · -- `Φ` carries every point of `{f ≤ c + ε}` into the lower sublevel or into a handle.
    refine eq_univ_of_forall fun y ↦ ?_
    obtain hy | hy := (hΦ y).2 y.property
    · exact Or.inl ⟨⟨Φ y, hy⟩, Subtype.ext (Φ.symm_apply_apply y)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      refine Or.inr (mem_iUnion.2 ⟨i, e i ⟨Φ y, hi⟩, Subtype.ext ?_⟩)
      rw [hχ, Homeomorph.symm_apply_apply, Φ.symm_apply_apply]
  · -- Distinct handles are disjoint.
    rintro i l hil y ⟨⟨w, rfl⟩, ⟨w', hw'⟩⟩
    have h : ((e i).symm w : M) = (e l).symm w' :=
      Φ.symm.injective ((congrArg Subtype.val hw').symm)
    exact absurd h ((hH hil).ne_of_mem ((e i).symm w).property ((e l).symm w').property)
  · -- A handle meets the lower sublevel in its attaching region.
    intro i a b hab
    have h : (a : M) = (e i).symm b := Φ.symm.injective (congrArg Subtype.val hab)
    obtain ⟨s, hs⟩ := hmem i ((e i).symm b) (h ▸ a.property)
    rw [Homeomorph.apply_symm_apply] at hs
    exact ⟨s, Subtype.ext (by rw [hα, hs, h]), hs⟩
  · -- The attaching maps are injective on compact spaces, with disjoint images.
    refine (α i).hom.continuous.isClosedEmbedding fun s s' h ↦ ?_
    have h₀ := congrArg Subtype.val h
    rw [hα, hα] at h₀
    obtain ⟨s₁, s₂⟩ := s
    obtain ⟨s₁', s₂'⟩ := s'
    have h' := (e i).symm.injective (Subtype.ext h₀)
    simp only [Prod.mk.injEq] at h' ⊢
    exact ⟨(TopCat.isClosedEmbedding_diskBoundaryInclusion (k i)).injective h'.1, h'.2⟩
  · rw [Function.onFun, disjoint_iff_forall_ne]
    rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ h
    exact (hH hil).ne_of_mem ((e i).symm _).property ((e l).symm _).property
        (congrArg Subtype.val h)
  · -- The attaching regions lie in the level `f⁻¹(c - ε)`.
    exact le_antisymm (α i s).property (hge i _)
  · -- `Φ` carries this point into the handle `H i` only, at the point `w` of the handle.
    have hw : Φ (χ i w) ∈ H i := by rw [hχ, Φ.apply_symm_apply]; exact ((e i).symm w).property
    have hwi (hw : Φ (χ i w) ∈ H i) : (⟨Φ (χ i w), hw⟩ : H i) = (e i).symm w :=
      Subtype.ext ((congrArg Φ (hχ i w)).trans (Φ.apply_symm_apply _))
    rw [hΦtop, mem_range_diskBoundaryInclusion_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun l hl ↦ ?_, fun h' ↦ absurd (mem_iUnion.2 ⟨i, hw⟩) h'⟩⟩
    · have := h.1 i hw
      rwa [hwi hw, Homeomorph.apply_symm_apply] at this
    · obtain rfl : i = l := by
        by_contra hil
        exact (hH hil).ne_of_mem hw hl rfl
      rwa [hwi hl, Homeomorph.apply_symm_apply]
  · -- Off the attaching regions, a point of the lower sublevel lies in no handle.
    have hH' : (x : M) ∉ ⋃ i, H i := by
      rw [mem_iUnion]
      rintro ⟨i, hi⟩
      obtain ⟨s, hs⟩ := hrange i ⟨x, hi⟩ x.property
      exact hx i ⟨s, Subtype.ext hs⟩
    have hΦx : Φ (j x) = x := by rw [hj, Φ.apply_symm_apply]
    rw [hΦtop, hΦx]
    exact ⟨fun h ↦ h.2 hH', fun h ↦ ⟨fun i hi ↦ absurd (mem_iUnion.2 ⟨i, hi⟩) hH', fun _ ↦ h⟩⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **Handle attachment in disjoint Morse charts, as a pushout** (Milnor, Remark 3.3). Let `f` be
smooth, and let `ψ i` be charts of `M` with pairwise disjoint sources, each containing the closed
ball of radius `√(2ε)` about `0` in its target, in which
`f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²` with `k i ≤ n`. Suppose the band `f⁻¹[c - ε, c + ε]`
is compact and its critical points lie in the chart sources. Write `M_a = {f ≤ a}`.

Then `M_{c+ε}` is obtained from `M_{c-ε}` by attaching one handle `𝔻 (k i) × 𝔻 (n - k i)` for each
chart: there are attaching maps `α i : ∂𝔻 (k i) × 𝔻 (n - k i) → M_{c-ε}`, maps
`χ i : 𝔻 (k i) × 𝔻 (n - k i) → M_{c+ε}` and `j : M_{c-ε} → M_{c+ε}` forming a pushout square in
`TopCat`. The attaching maps are closed embeddings with pairwise disjoint images in the level
`f⁻¹(c - ε)`. The level `f⁻¹(c + ε)` consists of the images of the tops
`𝔻 (k i) × ∂𝔻 (n - k i)` of the handles and of the points of `f⁻¹(c - ε)` off the attaching
regions. On the core sphere `∂𝔻 (k i) × {0}`, the attaching map `α i` is the attaching map
`s ↦ ψ i⁻¹(√ε • (s, 0))` of the cell of the chart `ψ i`
(`OpenPartialHomeomorph.morseAttachingMap`). -/
theorem exists_isPushout_sublevel_handles [Finite ι] (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε) (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source) :
    ∃ (α : ∀ i, TopCat.of (TopCat.diskBoundary.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶
        TopCat.of {x | f x ≤ c - ε})
      (χ : ∀ i, TopCat.of (TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶
        TopCat.of {x | f x ≤ c + ε})
      (j : TopCat.of {x | f x ≤ c - ε} ⟶ TopCat.of {x | f x ≤ c + ε}),
      IsPushout (Sigma.desc α) (Limits.Sigma.map fun i ↦ TopCat.ofHom
          ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap (ContinuousMap.id _)))
        j (Sigma.desc χ) ∧
      (∀ i, IsClosedEmbedding (α i)) ∧ Pairwise (Disjoint on fun i ↦ range (α i)) ∧
      (∀ i s, f (α i s : M) = c - ε) ∧
      (∀ i w, f (χ i w : M) = c + ε ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (n - k i))) ∧
      (∀ x, (∀ i, x ∉ range (α i)) → (f (j x : M) = c + ε ↔ f (x : M) = c - ε)) ∧
      ∀ i s, α i (s, diskCenter _) =
        (ψ i).toOpenPartialHomeomorph.morseAttachingMap (hk i) hε.le
          ((hball i).trans' (closedBall_subset_closedBall (Real.sqrt_le_sqrt_two_mul ε))) (hf i)
          s := by
  obtain ⟨H, e, Φ, hH, hge, he, -, hcore, hΦ, hΦtop⟩ :=
    exists_diffeomorph_sublevel_eq_union_handles hfs ψ hψ k hε hball hf hcompact hcrit
  -- Relabel the coordinates `{j | j < k i}` and `{j | k i ≤ j}` of each handle as `Fin (k i)` and
  -- `Fin (n - k i)`, carrying it to the standard discs `𝔻 (k i) × 𝔻 (n - k i)`.
  have hcard : ∀ i, Fintype.card {j : Fin n // ¬j.val < k i} = n - k i := fun i ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin_lt_of_le (hk i)]
  set R := fun i ↦ (EuclideanSpace.finCastLEEquiv ℝ (hk i)).symm
  set R' := fun i ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq (hcard i))
  obtain ⟨α, χ, j, hP, hemb, hdisj, hlev, htop, hbot, hα⟩ :=
    isPushout_of_handles hfs.continuous k Φ.toHomeomorph H
      (fun i ↦ (e i).trans <|
        (R i).closedBallHomeomorphDisk.{u}.prodCongr (R' i).closedBallHomeomorphDisk.{u})
      (fun i l hil ↦ (hψ hil).mono (hH i) (hH l)) hge (fun i x ↦ by simp [he]) hΦ
      fun x ↦ by simp [hΦtop x]
  refine ⟨α, χ, j, hP, hemb, hdisj, hlev, htop, hbot, fun i s ↦ Subtype.ext ?_⟩
  -- On the core sphere, undoing the relabelling gives the point `(s, 0)` of the core of the
  -- handle, which `e i⁻¹` sends to the point of the cell with coordinates `√ε • (s, 0)`.
  have hs : ((R i).closedBallHomeomorphDisk.{u}.prodCongr (R' i).closedBallHomeomorphDisk.{u}).symm
      (TopCat.diskBoundaryInclusion (k i) s, diskCenter _) =
        ((R i).closedBallHomeomorphDisk.symm (TopCat.diskBoundaryInclusion (k i) s),
          ⟨0, mem_closedBall_self zero_le_one⟩) :=
    Prod.ext (by simp [Homeomorph.prodCongr_symm]) (Subtype.ext (by simp))
  refine Eq.trans ?_ (OpenPartialHomeomorph.coe_morseAttachingMap_apply _ _ (hk i) hε.le s).symm
  simp only [hα, Homeomorph.symm_trans_apply, hs, hcore, OpenPartialHomeomorph.morseCellMap_def,
    LinearIsometryEquiv.coe_closedBallHomeomorphDisk_symm_apply,
    TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down, R, LinearIsometryEquiv.symm_symm,
    EuclideanSpace.sumComplEquivProd_symm_finCastLEEquiv]

/-- For some width `0 < ε ≤ δ`, normalized Morse charts at the finitely many critical points on
the level `f⁻¹(c)` of a Morse function satisfy the hypotheses of
`TauCeti.exists_isPushout_sublevel_handles`. -/
private theorem IsMorse.exists_morseCharts_of_isCompact (hf : IsMorse I f) {δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) ∧ ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0) ∧
        (∀ p, closedBall 0 √(2 * ε) ⊆ (ψ p).target) ∧
        (∀ p, ∀ y ∈ (ψ p).source,
          f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2) ∧
        IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) ∧
        criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ p, (ψ p).source := by
  obtain ⟨ε, hε, hεδ, hband, ψ, hψ, hψp⟩ :=
    hf.exists_admissible_morseCharts hδ hcompact (U := fun _ ↦ univ) fun _ _ ↦ Filter.univ_mem
  simp only [forall_and] at hψp
  obtain ⟨hmem, -, hzero, hball, hψf⟩ := hψp
  exact ⟨(hf.finite_criticalPoints_inter_level hδ.le hcompact).to_subtype, ε, hε, hεδ, ψ, hψ,
    fun p ↦ ⟨hmem p, hzero p⟩, hball, hψf,
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc (by linarith) (by linarith))),
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx.1, hband hx⟩, hmem _⟩⟩

/-- **Milnor's handle attachment theorem, as a pushout** (Milnor, Remark 3.3). Let `f` be a Morse
function on a Hausdorff manifold of dimension `m` whose band `f⁻¹[c - δ, c + δ]` is compact, for
some `0 < δ`, and write `M_a = {f ≤ a}` and `λ p` for the Morse index of `f` at a critical point
`p`. Then for some width `0 < ε ≤ δ`, the sublevel `M_{c+ε}` is obtained from `M_{c-ε}` by
attaching one handle `𝔻 (λ p) × 𝔻 (m - λ p)` at each critical point `p` on the level `f⁻¹(c)`: there
are attaching maps `α p : ∂𝔻 (λ p) × 𝔻 (m - λ p) → M_{c-ε}`, maps
`χ p : 𝔻 (λ p) × 𝔻 (m - λ p) → M_{c+ε}` and `j : M_{c-ε} → M_{c+ε}` forming a pushout square in
`TopCat`. The attaching maps are closed embeddings with pairwise disjoint images in the level
`f⁻¹(c - ε)`, and the level `f⁻¹(c + ε)` consists of the images of the tops
`𝔻 (λ p) × ∂𝔻 (m - λ p)` of the handles and of the points of `f⁻¹(c - ε)` off the attaching
regions. Indices `0` and `m` are included. -/
theorem IsMorse.exists_isPushout_sublevel_handles (hf : IsMorse I f) {δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∃ (α : ∀ p : ↥(criticalPoints I f ∩ f ⁻¹' {c}),
          TopCat.of (TopCat.diskBoundary.{u} (manifoldMorseIndex I f p) ×
            TopCat.disk.{u} (Module.finrank ℝ E - manifoldMorseIndex I f p)) ⟶
          TopCat.of {x | f x ≤ c - ε})
        (χ : ∀ p : ↥(criticalPoints I f ∩ f ⁻¹' {c}),
          TopCat.of (TopCat.disk.{u} (manifoldMorseIndex I f p) ×
            TopCat.disk.{u} (Module.finrank ℝ E - manifoldMorseIndex I f p)) ⟶
          TopCat.of {x | f x ≤ c + ε})
        (j : TopCat.of {x | f x ≤ c - ε} ⟶ TopCat.of {x | f x ≤ c + ε}),
        IsPushout (Sigma.desc α) (Limits.Sigma.map fun p ↦ TopCat.ofHom
            ((TopCat.diskBoundaryInclusion (manifoldMorseIndex I f p)).hom.prodMap
              (ContinuousMap.id _)))
          j (Sigma.desc χ) ∧
        (∀ p, IsClosedEmbedding (α p)) ∧ Pairwise (Disjoint on fun p ↦ range (α p)) ∧
        (∀ p s, f (α p s : M) = c - ε) ∧
        (∀ p w, f (χ p w : M) = c + ε ↔ w.2 ∈ range
          (TopCat.diskBoundaryInclusion (Module.finrank ℝ E - manifoldMorseIndex I f p))) ∧
        ∀ x, (∀ p, x ∉ range (α p)) → (f (j x : M) = c + ε ↔ f (x : M) = c - ε) := by
  obtain ⟨_, ε, hε, hεδ, ψ, hψ, -, hball, hψf, hband, hcrit⟩ :=
    hf.exists_morseCharts_of_isCompact hδ hcompact
  obtain ⟨α, χ, j, hP, hemb, hdisj, hlev, htop, hbot, -⟩ :=
    TauCeti.exists_isPushout_sublevel_handles hf.contMDiff ψ hψ _
      (fun _ ↦ manifoldMorseIndex_le_finrank) hε hball hψf hband hcrit
  exact ⟨ε, hε, hεδ, α, χ, j, hP, hemb, hdisj, hlev, htop, hbot⟩

/-- **Milnor's handle attachment theorem, as a homeomorphism with a pushout** (Milnor, Theorem 3.2
and Remark 3.3; Nicolaescu, Theorem 2.2.3 and Remark 2.2.5). Let `f` be a Morse function on a
Hausdorff manifold of dimension `m` whose band `f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`,
and write `M_a = {f ≤ a}` and `λ p` for the Morse index of `f` at a critical point `p`. Then for
some width `0 < ε ≤ δ` there is a closed embedding `φ` of the disjoint union, over the critical
points `p` on the level `f⁻¹(c)`, of the attaching regions `∂𝔻 (λ p) × 𝔻 (m - λ p)` into
`M_{c-ε}`, with image in the level `f⁻¹(c - ε)`, such that `M_{c+ε}` is homeomorphic to the
pushout in `TopCat` of `φ` and of the inclusion `TauCeti.TopCat.attachingRegionIncl` of the
attaching regions into the handles `𝔻 (λ p) × 𝔻 (m - λ p)`. Indices `0` and `m` are included. -/
theorem IsMorse.exists_homeomorph_pushout_handles (hf : IsMorse I f) {δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∃ φ : C((p : ↥(criticalPoints I f ∩ f ⁻¹' {c})) ×
          TopCat.attachingRegion.{u} (manifoldMorseIndex I f p) (Module.finrank ℝ E),
          {x | f x ≤ c - ε}),
        IsClosedEmbedding φ ∧ (∀ q, f (φ q : M) = c - ε) ∧
        Nonempty ({x | f x ≤ c + ε} ≃ₜ
          (pushout (TopCat.ofHom φ) (TopCat.ofHom (TopCat.attachingRegionIncl
            (fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦ manifoldMorseIndex I f p)
            (Module.finrank ℝ E))) : TopCat.{u})) := by
  obtain ⟨ε, hε, hεδ, α, χ, j, hP, hemb, hdisj, hlev, -⟩ :=
    hf.exists_isPushout_sublevel_handles hδ hcompact
  have : Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) :=
    (hf.finite_criticalPoints_inter_level hδ.le hcompact).to_subtype
  -- Glue the attaching maps and the characteristic maps of the coproduct square over the
  -- critical points; the attaching maps have pairwise disjoint images.
  have hP' : IsPushout (TopCat.ofHom (ContinuousMap.sigma fun p ↦ (α p).hom))
      (TopCat.ofHom (TopCat.attachingRegionIncl
        (fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦ manifoldMorseIndex I f p)
        (Module.finrank ℝ E))) j (TopCat.ofHom (ContinuousMap.sigma fun p ↦ (χ p).hom)) := by
    refine TopCat.isPushout_attachingRegionIncl_iff.2 ?_
    convert hP <;> ext <;> simp
  exact ⟨ε, hε, hεδ, ContinuousMap.sigma fun p ↦ (α p).hom,
    ContinuousMap.isClosedEmbedding_sigma hemb hdisj (locallyFinite_of_finite _),
    fun ⟨p, s⟩ ↦ hlev p s, ⟨TopCat.homeoOfIso hP'.isoPushout⟩⟩

/-- **Milnor's handle attachment theorem at a level with one critical point** (Milnor, Theorem 3.2).
If the only critical point of the Morse function `f` on the level `f⁻¹(c)` is `p`, of index `k` and
coindex `l = m - k`, then the coproducts of `TauCeti.IsMorse.exists_isPushout_sublevel_handles`
have the single summand `p`: for some width `0 < ε ≤ δ`, the sublevel `M_{c+ε}` is the pushout of
`M_{c-ε}` and the one handle `𝔻 k × 𝔻 l` along a closed embedding
`α : ∂𝔻 k × 𝔻 l → M_{c-ε}` into the level `f⁻¹(c - ε)`. The level `f⁻¹(c + ε)` consists of the
image of the top `𝔻 k × ∂𝔻 l` of the handle and of the points of `f⁻¹(c - ε)` off the attaching
region. -/
theorem IsMorse.exists_isPushout_sublevel_handle (hf : IsMorse I f) {δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) {p : M}
    (hp : criticalPoints I f ∩ f ⁻¹' {c} = {p}) {k l : ℕ} (hk : manifoldMorseIndex I f p = k)
    (hl : Module.finrank ℝ E - k = l) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∃ (α : TopCat.of (TopCat.diskBoundary.{u} k × TopCat.disk.{u} l) ⟶
          TopCat.of {x | f x ≤ c - ε})
        (χ : TopCat.of (TopCat.disk.{u} k × TopCat.disk.{u} l) ⟶ TopCat.of {x | f x ≤ c + ε})
        (j : TopCat.of {x | f x ≤ c - ε} ⟶ TopCat.of {x | f x ≤ c + ε}),
        IsPushout α (TopCat.ofHom ((TopCat.diskBoundaryInclusion k).hom.prodMap
          (ContinuousMap.id _))) j χ ∧
        IsClosedEmbedding α ∧ (∀ s, f (α s : M) = c - ε) ∧
        (∀ w, f (χ w : M) = c + ε ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion l)) ∧
        ∀ x, x ∉ range α → (f (j x : M) = c + ε ↔ f (x : M) = c - ε) := by
  subst hk hl
  obtain ⟨ε, hε, hεδ, α, χ, j, hpush, hemb, -, hlev, htop, hj⟩ :=
    hf.exists_isPushout_sublevel_handles hδ hcompact
  -- The critical points on the level form a one-point type, whose point is `p`.
  let _ : Unique ↥(criticalPoints I f ∩ f ⁻¹' {c}) :=
    { default := ⟨p, by simp [hp]⟩
      uniq := fun q ↦ Subtype.ext (by simpa [hp] using q.property) }
  refine ⟨ε, hε, hεδ, α default, χ default, j, hpush.of_iso (coproductUniqueIso _) (Iso.refl _)
    (coproductUniqueIso _) (Iso.refl _) ?_ ?_ ?_ ?_, hemb default, hlev default, htop default,
    fun x hx ↦ hj x fun q ↦ Subsingleton.elim q default ▸ hx⟩
  all_goals rw [← Iso.inv_comp_eq]; simp

/-- **Handles of index `0` add components** (Milnor, Theorem 3.2). Let `f` be a Morse function on
a Hausdorff manifold of dimension `m` whose band `f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`,
and suppose that every critical point of `f` on the level `f⁻¹(c)` has index `0`, as at a level of
local minima. The handle `𝔻 0 × 𝔻 m` at such a point has the empty attaching region `∂𝔻 0 × 𝔻 m`,
so the handle attachment of `TauCeti.IsMorse.exists_isPushout_sublevel_handles` glues nothing: for
some width `0 < ε ≤ δ`, the sublevel `{f ≤ c + ε}` is homeomorphic to the disjoint union of
`{f ≤ c - ε}` and one disc `𝔻 m` for each critical point on the level. Each disc is a new connected
component of the sublevel. -/
theorem IsMorse.exists_homeomorph_sublevel_sum_of_manifoldMorseIndex_eq_zero (hf : IsMorse I f)
    {δ : ℝ} (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)))
    (h0 : ∀ p ∈ criticalPoints I f ∩ f ⁻¹' {c}, manifoldMorseIndex I f p = 0) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ Nonempty ({x | f x ≤ c + ε} ≃ₜ
      {x | f x ≤ c - ε} ⊕
        (↥(criticalPoints I f ∩ f ⁻¹' {c}) × TopCat.disk.{u} (Module.finrank ℝ E))) := by
  obtain ⟨ε, hε, hεδ, α, χ, j, hpush, -⟩ := hf.exists_isPushout_sublevel_handles hδ hcompact
  refine ⟨ε, hε, hεδ, ⟨?_⟩⟩
  have hS₀ : ∀ {k : ℕ}, k = 0 → IsEmpty (TopCat.diskBoundary.{u} k) := by
    rintro _ rfl; infer_instance
  -- Every attaching region `∂𝔻 0 × 𝔻 m` is empty, so their coproduct is initial.
  have hinit : IsInitial (∐ fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
      TopCat.of (TopCat.diskBoundary.{u} (manifoldMorseIndex I f p) ×
        TopCat.disk.{u} (Module.finrank ℝ E - manifoldMorseIndex I f p))) := by
    have hX : IsEmpty ((∐ fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
        TopCat.of (TopCat.diskBoundary.{u} (manifoldMorseIndex I f p) ×
          TopCat.disk.{u} (Module.finrank ℝ E - manifoldMorseIndex I f p)) : TopCat.{u})) := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨p, y, -⟩ := (TopCat.sigmaIsoSigma _).hom x
      exact (hS₀ (h0 p p.property)).false y
    exact TopCat.isInitialPEmpty.ofIso (TopCat.isoOfHomeo Homeomorph.empty)
  -- So the pushout is the coproduct of the lower sublevel and the handles `𝔻 0 × 𝔻 m`.
  have hc := isCoproductOfIsInitialIsPushout _ _ _ _ hinit hpush.isColimit
  refine (TopCat.homeoOfIso (hc.coconePointUniqueUpToIso
    (TopCat.binaryCofanIsColimit _ _))).trans (Homeomorph.sumCongr (.refl _) ?_)
  -- The handle `𝔻 0 × 𝔻 m` is the disc `𝔻 m`, and the critical points on the level are finitely
  -- many, hence discrete, so the coproduct of the handles is their product with `𝔻 m`.
  have hD : ∀ {k : ℕ}, k = 0 →
      (TopCat.disk.{u} k × TopCat.disk.{u} (Module.finrank ℝ E - k)) ≃ₜ
        TopCat.disk.{u} (Module.finrank ℝ E) := by
    rintro _ rfl; exact Homeomorph.uniqueProd _ _
  have : Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) :=
    (hf.finite_criticalPoints_inter_level hδ.le hcompact).to_subtype
  exact (TopCat.homeoOfIso (TopCat.sigmaIsoSigma _)).trans <|
    ((IsHomeomorph.sigmaMap bijective_id fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
      (hD (h0 p p.property)).isHomeomorph).homeomorph _).trans (Homeomorph.sigmaEquivProd _ _)

/-- **Milnor's cell attachment theorem, from the handle attachment** (Milnor, Theorem 3.2 and
Remark 3.3). Let `f` be a Morse function on a Hausdorff manifold of dimension `m` whose band
`f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`, and write `M_a = {f ≤ a}` and `λ p` for the
Morse index of `f` at a critical point `p`. Then for some width `0 < ε ≤ δ` there are normalized
Morse charts `ψ p` at the critical points `p` on the level `f⁻¹(c)`, with pairwise disjoint sources,
`ψ p p = 0`, the closed ball of radius `√ε` in their targets, and in which
`f = c - Σ_{i < λ p} yᵢ² + Σ_{i ≥ λ p} yᵢ²`, and a handle pushout square of
`α p : ∂𝔻 (λ p) × 𝔻 (m - λ p) → M_{c-ε}`, `χ p : 𝔻 (λ p) × 𝔻 (m - λ p) → M_{c+ε}` and
`j : M_{c-ε} → M_{c+ε}` with all the properties of
`TauCeti.IsMorse.exists_isPushout_sublevel_handles`; moreover `j` is a closed embedding.

On the core sphere `∂𝔻 (λ p) × {0}`, the attaching map `α p` is the attaching map
`s ↦ ψ p⁻¹(√ε • (s, 0))` of the cell of the chart `ψ p`
(`OpenPartialHomeomorph.morseAttachingMap`). So the cores of the handles are attached as in Milnor's
cell attachment `TauCeti.morseCellAttachment`, the lower sublevel with one cell `𝔻 (λ p)` attached
along the attaching map of each chart. The comparison map `Φ` from `TauCeti.morseCellAttachment` to
`M_{c+ε}` restricts to `j` on `M_{c-ε}` and sends the `p`-th cell onto the core `x ↦ χ p (x, 0)`
of the `p`-th handle, so its image is the image of `j` together with the handle cores. It has a
left inverse `g` such that `Φ ∘ g` is homotopic to the identity of `M_{c+ε}` relative to that
image. So `M_{c+ε}` is homotopy equivalent, relative to the image of `M_{c-ε}` under `j`, to the
Morse cell attachment of the charts `ψ p`, whose attaching spheres are pairwise disjoint and
embedded in the level `f⁻¹(c - ε)`, each with the neighbourhood `α p (∂𝔻 (λ p) × 𝔻 (m - λ p))` in
that level. Indices `0` and `m` are included. -/
theorem IsMorse.exists_coreAttachment_sublevel_deformation (hf : IsMorse I f) {δ : ℝ}
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0) ∧
        ∃ (hball : ∀ p, closedBall 0 √ε ⊆ (ψ p).target)
          (hψ : ∀ p, ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2)
          (α : ∀ p : ↥(criticalPoints I f ∩ f ⁻¹' {c}),
            TopCat.of (TopCat.diskBoundary.{u} (manifoldMorseIndex I f p) ×
              TopCat.disk.{u} (Module.finrank ℝ E - manifoldMorseIndex I f p)) ⟶
            TopCat.of {x | f x ≤ c - ε})
          (χ : ∀ p : ↥(criticalPoints I f ∩ f ⁻¹' {c}),
            TopCat.of (TopCat.disk.{u} (manifoldMorseIndex I f p) ×
              TopCat.disk.{u} (Module.finrank ℝ E - manifoldMorseIndex I f p)) ⟶
            TopCat.of {x | f x ≤ c + ε})
          (j : TopCat.of {x | f x ≤ c - ε} ⟶ TopCat.of {x | f x ≤ c + ε}),
          IsPushout (Sigma.desc α) (Limits.Sigma.map fun p ↦ TopCat.ofHom
              ((TopCat.diskBoundaryInclusion (manifoldMorseIndex I f p)).hom.prodMap
                (ContinuousMap.id _)))
            j (Sigma.desc χ) ∧
          (∀ p, IsClosedEmbedding (α p)) ∧ Pairwise (Disjoint on fun p ↦ range (α p)) ∧
          (∀ p s, f (α p s : M) = c - ε) ∧
          (∀ p w, f (χ p w : M) = c + ε ↔ w.2 ∈ range
            (TopCat.diskBoundaryInclusion (Module.finrank ℝ E - manifoldMorseIndex I f p))) ∧
          (∀ x, (∀ p, x ∉ range (α p)) → (f (j x : M) = c + ε ↔ f (x : M) = c - ε)) ∧
          IsClosedEmbedding j ∧
          (∀ p s, α p (s, diskCenter _) = (ψ p).toOpenPartialHomeomorph.morseAttachingMap
            manifoldMorseIndex_le_finrank hε.le (hball p) (hψ p) s) ∧
          ∃ (Φ : morseCellAttachment (fun p ↦ (ψ p).toOpenPartialHomeomorph)
                (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le hball hψ ⟶
              TopCat.of {x | f x ≤ c + ε})
            (g : C(TopCat.of {x | f x ≤ c + ε}, morseCellAttachment
              (fun p ↦ (ψ p).toOpenPartialHomeomorph) (manifoldMorseIndex I f ·)
              (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le hball hψ)),
            morseCellAttachmentIncl (fun p ↦ (ψ p).toOpenPartialHomeomorph)
                (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le hball hψ ≫
              Φ = j ∧
            (∀ p, morseCellAttachmentCell (fun p ↦ (ψ p).toOpenPartialHomeomorph)
                (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le hball hψ
                p ≫ Φ =
              TopCat.ofHom ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (diskCenter _))) ≫
                χ p) ∧
            range Φ = range j ∪ ⋃ p, range (fun x ↦ χ p (x, diskCenter _)) ∧
            LeftInverse g Φ ∧ (ContinuousMap.id _).HomotopicRel (Φ.hom.comp g) (range Φ) := by
  obtain ⟨_, ε, hε, hεδ, ψ, hψ, hψ₀, hball, hψf, hband, hcrit⟩ :=
    hf.exists_morseCharts_of_isCompact hδ hcompact
  obtain ⟨α, χ, j, hP, hemb, hdisj, hlev, htop, hbot, hcore⟩ :=
    TauCeti.exists_isPushout_sublevel_handles hf.contMDiff ψ hψ _
      (fun _ ↦ manifoldMorseIndex_le_finrank) hε hball hψf hband hcrit
  have hball' (p : ↥(criticalPoints I f ∩ f ⁻¹' {c})) : closedBall 0 √ε ⊆ (ψ p).target :=
    (hball p).trans' (closedBall_subset_closedBall (Real.sqrt_le_sqrt_two_mul ε))
  -- The handle cores are attached along the attaching maps of the charts, so the Morse cell
  -- attachment is the pushout which attaches them.
  have hQ := isPushout_morseCellAttachment (fun p ↦ (ψ p).toOpenPartialHomeomorph)
    (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hball' hψf hε.le
  have hdesc : (Sigma.desc fun p ↦ TopCat.ofHom ((ContinuousMap.id _).prodMk
      (ContinuousMap.const _ (diskCenter _))) ≫ α p) =
      Sigma.desc fun p ↦ (ψ p).toOpenPartialHomeomorph.morseAttachingMap
        manifoldMorseIndex_le_finrank hε.le (hball' p) (hψf p) :=
    Sigma.hom_ext _ _ fun p ↦ by
      rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc]
      exact ConcreteCategory.hom_ext _ _ fun s ↦ hcore p s
  rw [← hdesc] at hQ
  exact ⟨ε, hε, hεδ, ψ, hψ, hψ₀, hball', hψf, α, χ, j, hP, hemb, hdisj,
    hlev, htop, hbot, TopCat.isClosedEmbedding_of_isPushout_handles hP, hcore,
    hP.exists_coreAttachment_deformation hQ⟩

end HandlePushout

end TauCeti
