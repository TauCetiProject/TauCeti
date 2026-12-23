/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Boundary
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Immersions of a manifold with boundary into the interior of another

Let `g : M → P` be an immersion of a manifold with boundary, modelled on the half-space
`𝓡∂ (m + 1)`, into a manifold `P` modelled on a vector space `E'`, and let `j : P → Q` be a local
diffeomorphism into a manifold with another model `J` on `E'`, for instance one with boundary. Then
`j ∘ g` is an immersion as soon as `m ≠ 0`.

The two composition lemmas for local diffeomorphisms do not apply, because `j` changes the model of
the target. An immersion normal form reads the map as `u ↦ L (u, 0)` in charts of the models, so the
target chart of `j ∘ g` must take its values in the interior of the range of `J`. An affine change
of the target chart arranges this, and it keeps the normal form linear provided that the source
chart does not send the point to `0`. For a half-space of dimension at least two, a translation
along the boundary moves the point away from `0`.

The hypothesis `m ≠ 0` cannot be dropped. The inclusion of `[0, 1)` into `(-1, 1)` is an immersion,
but it is not an immersion at `0` once `(-1, 1)` carries charts in the half-line `[0, ∞)`: a chart
of `[0, 1)` sends its boundary point to `0`, and a linear normal form would send it to the boundary
of the half-line, although `(-1, 1)` has no boundary.

## Main results

* `Manifold.IsImmersionAt.isLocalDiffeomorphAt_comp_of_halfSpace`: an immersion of a manifold with
  boundary of dimension at least two, followed by a local diffeomorphism changing the model of the
  target, is an immersion.
-/

public section

noncomputable section

open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace Manifold.IsImmersionAt

variable {m : ℕ} {k : ℕ∞ω} {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace G] {J : ModelWithCorners ℝ E' G}
  {M P Q : Type*} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q]

/-- The translation of the half-space by a vector `w` parallel to its boundary. -/
private def halfSpaceTranslation (k : ℕ∞ω) (w : EuclideanSpace ℝ (Fin (m + 1))) (hw : w 0 = 0) :
    PartialDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1))
      (EuclideanHalfSpace (m + 1)) k :=
  TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorphOfMemRangeIff
    (Homeomorph.addRight w).toOpenPartialHomeomorph
    (by
      simp only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight]
      fun_prop)
    (by
      simp only [Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.addRight_symm,
        Homeomorph.coe_addRight]
      fun_prop)
    fun z _ ↦ by simp [range_modelWithCornersEuclideanHalfSpace, hw]

private theorem halfSpaceTranslation_val (w : EuclideanSpace ℝ (Fin (m + 1))) (hw : w 0 = 0)
    (z : EuclideanHalfSpace (m + 1)) :
    (𝓡∂ (m + 1)) (halfSpaceTranslation k w hw z) = (𝓡∂ (m + 1)) z + w := by
  have hz : 0 ≤ (𝓡∂ (m + 1)) z 0 := z.property
  rw [halfSpaceTranslation, TauCeti.PartialDiffeomorph.coe_ofOpenPartialHomeomorphOfMemRangeIff,
    comp_apply, comp_apply, (𝓡∂ (m + 1)).right_inv]
  · simp
  · simpa [range_modelWithCornersEuclideanHalfSpace, hw] using hz

/-- A chart at a point `x` of a manifold with boundary of dimension at least two can be translated
along the boundary of the half-space, so that it does not send `x` to `0`. -/
private theorem exists_translated_chart [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
    [IsManifold (𝓡∂ (m + 1)) k M] (hm : m ≠ 0)
    {σ : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1))}
    (hσ : σ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) k M) (x : M) :
    ∃ σ' ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) k M, ∃ w, σ'.source = σ.source ∧
      (∀ y, (𝓡∂ (m + 1)) (σ' y) = (𝓡∂ (m + 1)) (σ y) + w) ∧ (𝓡∂ (m + 1)) (σ' x) ≠ 0 := by
  let i : Fin (m + 1) := ⟨1, by lia⟩
  have hi : (0 : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
  let w : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i (1 - ((𝓡∂ (m + 1)) (σ x)) i)
  have hw : w 0 = 0 := by simp [w, hi]
  let T := halfSpaceTranslation k w hw
  have hT (z) : (𝓡∂ (m + 1)) (T z) = (𝓡∂ (m + 1)) z + w := halfSpaceTranslation_val w hw z
  have hTs (z) : z ∈ T.source := by simp [T, halfSpaceTranslation]
  refine ⟨σ.trans T.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, w,
    Subset.antisymm (fun _ hy ↦ hy.1) fun _ hy ↦ ⟨hy, hTs _⟩, fun y ↦ hT (σ y), fun h0 ↦ ?_⟩
  · exact T.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hσ).mono fun _ hy ↦ hy.1)
      fun _ _ ↦ hTs _
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hσ).comp
      (T.symm.contMDiffOn.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2
  · have h1 : ((𝓡∂ (m + 1)) (σ x) + w) i = 0 := by
      rw [← hT]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) h0
    simp [w] at h1

/-- A nonzero vector can be moved into the interior of the range of a model with corners by a
continuous linear automorphism. -/
private theorem exists_apply_mem_interior_range (J : ModelWithCorners ℝ E' G) {a : E'}
    (ha : a ≠ 0) : ∃ A : E' ≃L[ℝ] E', A a ∈ interior (range J) := by
  have : Nontrivial E' := ⟨_, _, ha⟩
  obtain ⟨b₀, hb₀⟩ := J.nonempty_interior
  have := Module.punctured_nhds_neBot ℝ E' b₀
  obtain ⟨b, hb, hb0⟩ :=
    (infinite_of_mem_nhds b₀ (isOpen_interior.mem_nhds hb₀)).nontrivial.exists_ne 0
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) ha hb0
  exact ⟨A, hA.symm ▸ hb⟩

/-- A chart `ρ` of a manifold modelled on a vector space, followed by an affine change of
coordinates `v ↦ A (v + t)` and read through a partial diffeomorphism `Φ` onto a manifold with model
`J`, is a chart of that manifold wherever its values lie in the interior of the range of `J`. -/
private theorem exists_affine_chart [ChartedSpace E' P] [ChartedSpace G Q] [IsManifold J k Q]
    (Φ : PartialDiffeomorph 𝓘(ℝ, E') J P Q k) {ρ : OpenPartialHomeomorph P E'}
    (hρ : ρ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') k P) (A : E' ≃L[ℝ] E') (t : E') :
    ∃ c ∈ IsManifold.maximalAtlas J k Q, ∀ p ∈ Φ.source, p ∈ ρ.source →
      A (ρ p + t) ∈ interior (range J) → Φ p ∈ c.source ∧ J (c (Φ p)) = A (ρ p + t) := by
  let B : E' ≃ₜ E' := (Homeomorph.addRight t).trans A.toHomeomorph
  have hB (v : E') : B v = A (v + t) := by simp [B]
  have hBs (v : E') : B.symm v = A.symm v - t := by
    rw [Homeomorph.symm_apply_eq, hB, sub_add_cancel, A.apply_symm_apply]
  have hBk : ContDiff ℝ k B := by
    rw [funext hB]
    fun_prop
  have hBk' : ContDiff ℝ k B.symm := by
    rw [funext hBs]
    fun_prop
  let e := (Φ.toOpenPartialHomeomorph.symm.trans ρ).trans B.toOpenPartialHomeomorph
  have he : ContMDiffOn J 𝓘(ℝ, E') k e e.source :=
    hBk.contMDiff.comp_contMDiffOn <| (contMDiffOn_of_mem_maximalAtlas hρ).comp
      (Φ.symm.contMDiffOn.mono fun _ hy ↦ hy.1.1) fun _ hy ↦ hy.1.2
  have he' : ContMDiffOn 𝓘(ℝ, E') J k e.symm e.target :=
    Φ.contMDiffOn.comp ((contMDiffOn_symm_of_mem_maximalAtlas hρ).comp
      hBk'.contMDiff.contMDiffOn fun _ hy ↦ hy.2.1) fun _ hy ↦ hy.2.2
  refine ⟨e.trans J.interiorChart.symm,
    OpenPartialHomeomorph.trans_interiorChart_symm_mem_maximalAtlas he he',
    fun p hp hpρ hpJ ↦ ?_⟩
  have hΦp : Φ.toOpenPartialHomeomorph.symm (Φ p) = p := Φ.left_inv hp
  have hep : e (Φ p) = A (ρ p + t) := by
    simp only [e, OpenPartialHomeomorph.coe_trans, comp_apply, hΦp,
      Homeomorph.toOpenPartialHomeomorph_apply, hB]
  refine ⟨⟨⟨⟨Φ.map_source hp, (congrArg (· ∈ ρ.source) hΦp).mpr hpρ⟩, mem_univ _⟩, ?_⟩, ?_⟩
  · rwa [mem_preimage, OpenPartialHomeomorph.symm_symm, hep, OpenPartialHomeomorph.symm_source,
      ModelWithCorners.interiorChart_target]
  · rw [OpenPartialHomeomorph.coe_trans, comp_apply, hep, ModelWithCorners.interiorChart_coe_symm,
      J.right_inv (interior_subset hpJ)]

variable [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [ChartedSpace E' P] [ChartedSpace G Q]
  [IsManifold (𝓡∂ (m + 1)) k M] [IsManifold J k Q]

/-- **An immersion of a manifold with boundary, followed by a local diffeomorphism which changes the
model of the target.** Let `M` have boundary and dimension `m + 1 ≥ 2`, let `g : M → P` be an
immersion at `x` into a manifold modelled on the vector space `E'`, and let `j : P → Q` be a local
diffeomorphism at `g x` into a manifold with any model on `E'`. Then `j ∘ g` is an immersion at
`x`. This fails for `m = 0`; see the module documentation. -/
theorem isLocalDiffeomorphAt_comp_of_halfSpace (hm : m ≠ 0) {g : M → P} {j : P → Q} {x : M}
    (hg : IsImmersionAt (𝓡∂ (m + 1)) 𝓘(ℝ, E') k g x)
    (hj : IsLocalDiffeomorphAt 𝓘(ℝ, E') J k j (g x)) :
    IsImmersionAt (𝓡∂ (m + 1)) J k (j ∘ g) x := by
  obtain ⟨Φ, hxΦ, -, hΦ⟩ := hj.exists_partialDiffeomorph_eqOn Filter.univ_mem
  have h := hg.isImmersionAtOfComplement_complement
  set L := h.equiv
  obtain ⟨σ, hσ, w, hσs, hσw, hσx⟩ :=
    exists_translated_chart hm h.domChart_mem_maximalAtlas x
  have hLx : L ((𝓡∂ (m + 1)) (σ x), 0) ≠ 0 := by
    rw [Ne, ← map_zero L, L.injective.eq_iff]
    exact fun h0 ↦ hσx (congrArg Prod.fst h0)
  obtain ⟨A, hA⟩ := exists_apply_mem_interior_range J hLx
  obtain ⟨c, hc, hcΦ⟩ := exists_affine_chart Φ h.codChart_mem_maximalAtlas A (L (w, 0))
  -- By linearity, the translations of the two charts preserve the normal form of `g`.
  have hW {y : M} (hy : y ∈ σ.source) :
      h.codChart (g y) + L (w, 0) = L ((𝓡∂ (m + 1)) (σ y), 0) := by
    have hy' : y ∈ (h.domChart.extend (𝓡∂ (m + 1))).source := by
      rwa [OpenPartialHomeomorph.extend_source, ← hσs]
    have hW := h.writtenInCharts ((h.domChart.extend (𝓡∂ (m + 1))).map_source hy')
    rw [comp_apply, comp_apply, (h.domChart.extend (𝓡∂ (m + 1))).left_inv hy'] at hW
    rw [hσw, ← add_zero (0 : hg.complement), ← Prod.mk_add_mk, map_add, add_zero]
    exact congrArg (· + L (w, 0)) hW
  -- Shrink the source to the points whose normal form lies in the interior of the range of `J`.
  obtain ⟨V, hVΦ, hV, hxV⟩ := mem_nhds_iff.1 <|
    hg.contMDiffAt.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ)
  have hxσ : x ∈ σ.source := hσs ▸ h.mem_domChart_source
  let O : Set M := V ∩ (σ.source ∩ σ ⁻¹'
    ((fun z ↦ A (L ((𝓡∂ (m + 1)) z, 0))) ⁻¹' interior (range J)))
  have hO : IsOpen O := hV.inter <| σ.isOpen_inter_preimage <| isOpen_interior.preimage <| by
    fun_prop
  have key {y : M} (hy : y ∈ O) :
      j (g y) ∈ c.source ∧ J (c (j (g y))) = A (L ((𝓡∂ (m + 1)) (σ y), 0)) := by
    have := hcΦ (g y) (hVΦ hy.1) (h.source_subset_preimage_source (hσs ▸ hy.2.1))
    rw [hW hy.2.1, ← hΦ (hVΦ hy.1)] at this
    exact this hy.2.2
  have hσO : (σ.restr O).source = σ.source ∩ O := σ.restr_source' _ hO
  have hxO : x ∈ O := ⟨hxV, hxσ, hA⟩
  refine IsImmersionAt.mk_of_charts (L.trans A) (σ.restr O) c (hσO ▸ ⟨hxσ, hxO⟩) (key hxO).1
    (restr_mem_maximalAtlas _ hσ hO) hc (fun y hy ↦ (key (hσO ▸ hy).2).1) fun u hu ↦ ?_
  have hy := ((σ.restr O).extend (𝓡∂ (m + 1))).map_target hu
  rw [OpenPartialHomeomorph.extend_source, hσO] at hy
  have hu' := ((σ.restr O).extend (𝓡∂ (m + 1))).right_inv hu
  refine (key hy.2).2.trans ?_
  exact congrArg (fun v ↦ A (L (v, 0))) hu'

end Manifold.IsImmersionAt
