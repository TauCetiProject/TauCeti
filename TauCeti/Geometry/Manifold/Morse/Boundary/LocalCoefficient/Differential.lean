/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.IndexTwo
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.PathSpace.Moore.Comparison.Homotopic

/-!
# The Morse boundary with local coefficients squares to zero

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, `𝔬 : TauCeti.MorseOrientation f X` orientations of the unstable
manifolds, and `L` a local coefficient system on `M`. This file proves that the Morse boundary with
coefficients in `L`, `TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`, squares to zero
(`IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary`). The manifold need not be
orientable, and `L` is arbitrary.

By `IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_iff` this amounts to the
vanishing, between critical points `p` and `r`, of the sum over the broken index-two trajectories
of their signs times the transports along their paths
(`IsMorseSmale.finsum_brokenTrajectorySign_smul_transport_eq_zero`). It suffices that, for every
homotopy class `γ` of paths from `p` to `r`, the signs of the broken trajectories whose paths lie
in `γ` sum to zero. This refines the integral statement
`IsMorseSmale.finsum_mem_brokenTrajectorySign_eq_zero`, whose proof counts the oriented endpoints of
the compactified space of index-two trajectories, recorded by pairs of points on two levels. The
count holds in each class of a locally constant labelling of that space
(`IsMorseSmale.finsum_mem_sep_brokenTrajectorySign_eq_zero_of_isLocallyConstant`), so it remains to
label each point of the compactified space by a path class, locally constantly, and to check that
a broken trajectory is labelled by the class of its path.

* **The labelling.** Record the broken trajectories from `p` to `r` on countably many levels
  avoiding the critical values and dense in `ℝ`; the record of a broken trajectory carries a Moore
  path from `p` to `r` (`TauCeti.IsAdaptedPseudoGradient.morseLevelPath`), continuous in the record.
  Reading two separating levels identifies the space of these records with the compactified space
  of pairs (`IsMorseSmale.exists_homeomorph_closure_morseTrajectoryPairs`), which is locally path
  connected, being modelled on the half-line. A path of records is a path of Moore paths between
  fixed ends, so their reparametrizations are homotopic
  (`TauCeti.MoorePathBetween.homotopic_toPath_of_joined`): the class of the Moore path is locally
  constant.
* **Broken trajectories.** The record of a broken trajectory through `q` is the concatenation of the
  records of its two components, so its Moore path is the concatenation of their Moore paths
  (`TauCeti.IsAdaptedPseudoGradient.morseLevelPath_morseRecordsConcat`), each homotopic to the path
  traced by its trajectory (`TauCeti.IsAdaptedPseudoGradient.homotopic_toPath_morseLevelPath`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `finsum_brokenTrajectorySign_smul_apply_brokenTrajectoryPathClass_eq_zero`: the signs of the
  broken index-two trajectories between two critical points, weighted by any function of the
  homotopy classes of their paths, sum to zero.
* `finsum_brokenTrajectorySign_smul_transport_eq_zero`: the signed transports along the broken
  index-two trajectories between two critical points cancel.
* `twistedMorseBoundary_comp_twistedMorseBoundary`: the Morse boundary with coefficients in a local
  system squares to zero.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and `∂² = 0` over `ℤ`).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (the compactified spaces of trajectories of index difference two).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, §2, where broken trajectories are evaluated into Moore paths, so that
  the moduli spaces carry the classes of their paths.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X}

/-! ### The path classes of recorded broken trajectories -/

section PathClass

variable (hf : IsMorse 𝓘(ℝ, E) f) {ι : Type*} {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

variable (hX) in
/-- The Moore path from `p` to `r` of a recorded broken trajectory. -/
private noncomputable def recordMoorePath (p r : criticalPoints 𝓘(ℝ, E) f) :
    C(hX.morseBrokenTrajectorySpace c p r, MoorePathBetween M p r) where
  toFun w := ⟨hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo
      (hdense p r)) (inclusion (morseBrokenTrajectorySpace_subset (p : M) r) w),
    hX.source_morseLevelPath .., hX.target_morseLevelPath ..⟩
  continuous_toFun :=
    ((hX.morseLevelPath hf _).continuous.comp (continuous_inclusion _)).subtype_mk _

/-- The Moore path of a recorded broken trajectory is the Moore path of its record. -/
private theorem toMoorePath_recordMoorePath {p r : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c p r) :
    (hX.recordMoorePath hf hdense p r w).toMoorePath =
      hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo
        (hdense p r)) (inclusion (morseBrokenTrajectorySpace_subset (p : M) r) w) :=
  MoorePathBetween.toMoorePath_mk _ _

/-- The path of a recorded broken trajectory is the reparametrization of the Moore path of its
record. -/
private theorem toPath_recordMoorePath {p r : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c p r) :
    (hX.recordMoorePath hf hdense p r w).toPath =
      (hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo
        (hdense p r)) (inclusion (morseBrokenTrajectorySpace_subset (p : M) r)
          w)).toPath.cast (hX.source_morseLevelPath ..).symm
        (hX.target_morseLevelPath ..).symm := by
  ext s
  simp only [MoorePathBetween.toPath_apply, toMoorePath_recordMoorePath, Path.cast_coe,
    MoorePath.toPath_apply]

variable (hX) in
/-- The homotopy class of the path of a recorded broken trajectory from `p` to `r`: the class of its
Moore path. -/
private noncomputable def recordPathClass {p r : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c p r) : Path.Homotopic.Quotient (p : M) r :=
  .mk (hX.recordMoorePath hf hdense p r w).toPath

/-- **The labelling is locally constant** on a locally path connected space of records: records
joined by a path have Moore paths joined by a path of Moore paths between the same ends, whose
reparametrizations are homotopic. -/
private theorem isLocallyConstant_recordPathClass {p r : criticalPoints 𝓘(ℝ, E) f}
    [LocallyPathConnectedSpace (hX.morseBrokenTrajectorySpace c p r)] :
    IsLocallyConstant (hX.recordPathClass hf hdense (p := p) (r := r)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun w ↦ ?_
  filter_upwards [(IsOpen.pathComponent w).mem_nhds (mem_pathComponent_self w)] with w' hw'
  exact Path.Homotopic.Quotient.eq.2 (MoorePathBetween.homotopic_toPath_of_joined
    (hw'.symm.map (hX.recordMoorePath hf hdense p r).continuous))

variable (h : hX.IsMorseSmale)

include h in
/-- **A trajectory of index difference one is labelled by the class of its path.** -/
private theorem recordPathClass_eq_trajectoryPathClass {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y) :
    hX.recordPathClass hf hdense w = hX.trajectoryPathClass
      (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind w) := by
  rw [recordPathClass, toPath_recordMoorePath, trajectoryPathClass_def]
  exact Path.Homotopic.Quotient.eq.2 (hX.homotopic_toPath_morseLevelPath hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property)
    (ne_of_manifoldMorseIndex_eq_add_one hind) (hX.morseTrajectorySlice_subset x y
      (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind w).property)
    (inclusion (morseBrokenTrajectorySpace_subset _ _) w)
    (h.exists_flow_morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind
      w))

variable (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- **A concatenation is labelled by the concatenation of the classes.** -/
private theorem recordPathClass_morseBrokenTrajectorySpaceComp (x y z : criticalPoints 𝓘(ℝ, E) f)
    (w : hX.morseBrokenTrajectorySpace c x y × hX.morseBrokenTrajectorySpace c y z) :
    hX.recordPathClass hf hdense (hX.morseBrokenTrajectorySpaceComp hc x y z w) =
      (hX.recordPathClass hf hdense w.1).trans (hX.recordPathClass hf hdense w.2) := by
  have hγ : hX.recordMoorePath hf hdense x z (hX.morseBrokenTrajectorySpaceComp hc x y z w) =
      (hX.recordMoorePath hf hdense x y w.1).trans (hX.recordMoorePath hf hdense y z w.2) := by
    refine MoorePathBetween.ext ?_
    simp only [MoorePathBetween.toMoorePath_trans, toMoorePath_recordMoorePath,
      inclusion_morseBrokenTrajectorySpaceComp]
    exact hX.morseLevelPath_morseRecordsConcat hf (hdense x z)
      (fun i ↦ hc i y) _
  unfold recordPathClass
  rw [hγ, ← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.2 (MoorePathBetween.homotopic_toPath_trans _ _)

include h in
/-- **A broken trajectory is labelled by the class of its path.** The record of a broken
index-two trajectory `b = (q, z₁, z₂)`, the concatenation at `q` of the records of the trajectories
through `z₁` and `z₂`, is labelled by the class of the concatenated path of `b`. -/
private theorem recordPathClass_morseBrokenTrajectorySpaceComp_symm
    {p r : criticalPoints 𝓘(ℝ, E) f} (b : criticalPoints 𝓘(ℝ, E) f × M × M)
    (hb : b ∈ hX.morseBrokenTrajectorySet p r) :
    hX.recordPathClass hf hdense (hX.morseBrokenTrajectorySpaceComp hc p b.1 r
      ((h.morseBrokenTrajectorySpaceEquivSlice hf (hdense p b.1)
          (hX.mem_morseBrokenTrajectorySet.1 hb).1).symm
          ⟨b.2.1, (hX.mem_morseBrokenTrajectorySet.1 hb).2.2.1⟩,
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense b.1 r)
          (hX.mem_morseBrokenTrajectorySet.1 hb).2.1).symm
          ⟨b.2.2, (hX.mem_morseBrokenTrajectorySet.1 hb).2.2.2⟩)) =
      hX.brokenTrajectoryPathClass ⟨b, hb⟩ := by
  rw [recordPathClass_morseBrokenTrajectorySpaceComp hf hdense hc,
    recordPathClass_eq_trajectoryPathClass hf hdense h (hX.mem_morseBrokenTrajectorySet.1 hb).1,
    recordPathClass_eq_trajectoryPathClass hf hdense h (hX.mem_morseBrokenTrajectorySet.1 hb).2.1,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, brokenTrajectoryPathClass_def]

end PathClass

namespace IsMorseSmale

/-! ### Local constancy of the labelling -/

section LocallyConstant

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p r : criticalPoints 𝓘(ℝ, E) f}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2) {c₁ c₂ : ℝ}
  (hr₂ : f r < c₂) (h₂₁ : c₂ < c₁) (h₁p : c₁ < f p)
  (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Ioo (f r) (f p) → f x ∈ Ioo c₂ c₁)
include h hf hind hr₂ h₂₁ h₁p hgap

/-- **The compactified space of index-two trajectories is locally path connected**, being
modelled on the half-line. -/
private theorem locallyPathConnectedSpace_closure :
    LocallyPathConnectedSpace (closure (hX.morseTrajectoryPairs p r c₁ c₂)) := by
  have hdiff := h.closure_diff_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap
  obtain ⟨C, -⟩ := exists_chartedSpace_euclideanHalfSpace_one_boundary_eq (F := ℝ)
    (B := {x : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
      (x : M × M) ∉ hX.morseTrajectoryPairs p r c₁ c₂}) (Module.finrank_self ℝ)
    (fun x hx ↦ h.exists_homeomorph_Ico_of_mem_morseBrokenTrajectoryPairs hf x
      (hdiff ▸ ⟨x.property, hx⟩))
    (fun x hx ↦ h.exists_nhds_homeomorph_of_mem_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap
      x.property (not_not.1 hx))
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 1) _

/-- **Broken trajectories cancel with signs in each homotopy class of paths.** Between critical
points `p` and `r` with `ind p = ind r + 2`, for any homotopy class `γ` of paths from `p` to `r`,
the signs of the broken index-two trajectories whose concatenated paths lie in `γ` sum to zero. -/
private theorem finsum_mem_brokenTrajectorySign_eq_zero_of_levels (𝔬 : MorseOrientation f X)
    (ℓ : criticalPoints 𝓘(ℝ, E) f × M × M → Path.Homotopic.Quotient (p : M) r)
    (hℓ : ∀ x : hX.morseBrokenTrajectorySet p r, ℓ x = hX.brokenTrajectoryPathClass x)
    (γ : Path.Homotopic.Quotient (p : M) r) :
    ∑ᶠ c ∈ {c ∈ hX.morseBrokenTrajectorySet p r | ℓ c = γ}, hX.brokenTrajectorySign 𝔬 p r c =
      0 := by
  -- Record the broken trajectories on dense regular levels, two of which separate.
  obtain ⟨S, hSc, hSd, hS⟩ := hf.exists_countable_dense_forall_apply_notMem
  have := hSc.to_subtype
  set c : S → ℝ := Subtype.val
  have hd : closure (range c) = univ := by rw [Subtype.range_coe]; exact hSd.closure_eq
  have hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c) :=
    fun _ _ ↦ hd ▸ subset_univ _
  have hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x :=
    fun i x h ↦ hS x x.property (h ▸ i.property)
  obtain ⟨i₁, hi₁⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range h₁p (hd ▸ subset_univ _)
  obtain ⟨i₂, hi₂⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hr₂ (hd ▸ subset_univ _)
  set j₁ : c ⁻¹' Ioo (f r) (f p) := ⟨i₁, (hr₂.trans h₂₁).trans hi₁.1, hi₁.2⟩
  set j₂ : c ⁻¹' Ioo (f r) (f p) := ⟨i₂, hi₂.1, hi₂.2.trans (h₂₁.trans h₁p)⟩
  have hgap' (x) (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) (hxv : f x ∈ Ioo (f r) (f p)) :
      f x ∈ Ioo (c j₂) (c j₁) :=
    ⟨hi₂.2.trans (hgap x hx hxv).1, (hgap x hx hxv).2.trans hi₁.1⟩
  have hr₂' : f r < c j₂ := hi₂.1
  have h₂₁' : c j₂ < c j₁ := (hi₂.2.trans h₂₁).trans hi₁.1
  have h₁p' : c j₁ < f p := hi₁.2
  -- The records are the compactified space of pairs on these two levels.
  obtain ⟨Ψ, hΨ, -⟩ := h.exists_homeomorph_closure_morseTrajectoryPairs hf hc hind hgap'
  have := locallyPathConnectedSpace_closure h hf hind hr₂' h₂₁' h₁p' hgap'
  have := Ψ.symm.locallyPathConnectedSpace
  -- The path classes of the records label the compactified space locally constantly.
  have hg := (isLocallyConstant_recordPathClass hf hdense (p := p) (r := r)).comp_continuous
    Ψ.symm.continuous
  refine h.finsum_mem_sep_brokenTrajectorySign_eq_zero_of_isLocallyConstant hf 𝔬 hind hr₂' h₂₁'
    h₁p' hgap' hg (fun b hb x hx ↦ ?_) γ
  -- The pair recording a broken trajectory through `q` reads the concatenation of the records of
  -- its components on the two levels, which lie on either side of `f q`.
  obtain ⟨hpq, hqr, hz₁, hz₂⟩ := hX.mem_morseBrokenTrajectorySet.1 hb
  have hfq := hgap' b.1 b.1.property ⟨hX.value_lt_of_mem_morseTrajectorySlice
    (ne_of_manifoldMorseIndex_eq_add_one hqr) hz₂, hX.value_lt_of_mem_morseTrajectorySlice
    (ne_of_manifoldMorseIndex_eq_add_one hpq) hz₁⟩
  have hΨb : Ψ.symm x = hX.morseBrokenTrajectorySpaceComp hc p b.1 r
      ((h.morseBrokenTrajectorySpaceEquivSlice hf (hdense p b.1) hpq).symm
        ⟨b.2.1, hz₁⟩,
      (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense b.1 r) hqr).symm
        ⟨b.2.2, hz₂⟩) := by
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hΨ, hx, coe_morseBrokenTrajectorySpaceComp_apply,
      concatLevelRecords_of_lt (fun i ↦ hc i b.1) _ _ (show f b.1 < c j₁ from hfq.2),
      concatLevelRecords_of_gt (fun i ↦ hc i b.1) _ _ (show c j₂ < f b.1 from hfq.1)]
    simp only [coe_morseBrokenTrajectorySpaceEquivSlice_symm_apply, Set.domRestrict_apply]
  rw [Function.comp_apply, hΨb,
    recordPathClass_morseBrokenTrajectorySpaceComp_symm hf hdense h hc b hb, hℓ ⟨b, hb⟩]

end LocallyConstant

/-! ### `∂² = 0` with local coefficients -/

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M))
include h hf

/-- **Broken index-two trajectories cancel in every weight depending on their path class.** Let `X`
be a Morse–Smale pseudo-gradient adapted to a Morse function on a compact boundaryless manifold,
with orientation data `𝔬`. For a function `w` on the homotopy classes of paths from `p` to `r`, with
values in an additive commutative group, the sum over the broken index-two trajectories from `p` to
`r` of their signs times the values of `w` on the classes of their concatenated paths vanishes.
Indeed, within each homotopy class of paths the signs of the broken trajectories sum to zero. -/
theorem finsum_brokenTrajectorySign_smul_apply_brokenTrajectoryPathClass_eq_zero {A : Type*}
    [AddCommGroup A] (p r : criticalPoints 𝓘(ℝ, E) f)
    (w : Path.Homotopic.Quotient (p : M) r → A) :
    ∑ᶠ x : hX.morseBrokenTrajectorySet p r,
      hX.brokenTrajectorySign 𝔬 p r x • w (hX.brokenTrajectoryPathClass x) = 0 := by
  classical
  rcases (hX.morseBrokenTrajectorySet p r).eq_empty_or_nonempty with h0 | ⟨b₀, hb₀⟩
  · have : IsEmpty (hX.morseBrokenTrajectorySet p r) := by rw [h0]; infer_instance
    exact finsum_of_isEmpty _
  -- A broken trajectory forces `ind p = ind r + 2` and `f r < f p`.
  obtain ⟨hpq, hqr, hz₁, hz₂⟩ := hX.mem_morseBrokenTrajectorySet.1 hb₀
  have hlt : f r < f p :=
    (hX.value_lt_of_mem_morseTrajectorySlice (ne_of_manifoldMorseIndex_eq_add_one hqr) hz₂).trans
      (hX.value_lt_of_mem_morseTrajectorySlice (ne_of_manifoldMorseIndex_eq_add_one hpq) hz₁)
  obtain ⟨c₁, c₂, hr₂, h₂₁, h₁p, hgap⟩ := hf.exists_lt_lt_forall_mem_Ioo hlt
  -- Label every triple by the path class of the broken trajectory it is, if it is one.
  set ℓ : criticalPoints 𝓘(ℝ, E) f × M × M → Path.Homotopic.Quotient (p : M) r := fun b ↦
    if hb : b ∈ hX.morseBrokenTrajectorySet p r then hX.brokenTrajectoryPathClass ⟨b, hb⟩
    else hX.brokenTrajectoryPathClass ⟨b₀, hb₀⟩
  have hℓ (x : hX.morseBrokenTrajectorySet p r) : ℓ x = hX.brokenTrajectoryPathClass x := by
    simp only [ℓ, x.property, ↓reduceDIte]
  have hfin := h.finite_morseBrokenTrajectorySet hf p r
  -- Group the broken trajectories by their path classes.
  rw [finsum_congr fun x ↦ by rw [← hℓ x], finsum_set_coe_eq_finsum_mem
      (f := fun b ↦ hX.brokenTrajectorySign 𝔬 p r b • w (ℓ b))
      (hX.morseBrokenTrajectorySet p r),
    finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.sum_fiberwise_of_maps_to (fun b hb ↦ Finset.mem_image_of_mem ℓ hb)]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.1 hb).2], ← Finset.sum_smul]
  have hsum := finsum_mem_brokenTrajectorySign_eq_zero_of_levels h hf (by omega) hr₂ h₂₁ h₁p hgap
    𝔬 ℓ hℓ γ
  rw [← finsum_mem_coe_finset, Finset.coe_filter]
  simp only [Set.Finite.mem_toFinset]
  rw [hsum, zero_smul]

/-- **The signed transports along broken index-two trajectories cancel.** For a local coefficient
system `L` and any two critical points `p` and `r`, the sum over the broken index-two trajectories
from `p` to `r` of their signs times the transports of `a ∈ L(p)` along their concatenated paths
vanishes. -/
theorem finsum_brokenTrajectorySign_smul_transport_eq_zero (p r : criticalPoints 𝓘(ℝ, E) f)
    (a : L.obj (FundamentalGroupoid.mk (p : M))) :
    ∑ᶠ x : hX.morseBrokenTrajectorySet p r,
      hX.brokenTrajectorySign 𝔬 p r x •
        LocalCoefficientSystem.transport L (hX.brokenTrajectoryPathClass x) a = 0 :=
  h.finsum_brokenTrajectorySign_smul_apply_brokenTrajectoryPathClass_eq_zero hf 𝔬 p r
    fun γ ↦ LocalCoefficientSystem.transport L γ a

/-- **The Morse boundary with local coefficients squares to zero.** For a Morse function on a
compact boundaryless manifold, a Morse–Smale adapted pseudo-gradient, any orientations of the
unstable manifolds and any local coefficient system `L`, the Morse boundary with coefficients in
`L` satisfies `∂ ∘ ∂ = 0`. The manifold need not be orientable. -/
theorem twistedMorseBoundary_comp_twistedMorseBoundary :
    hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0 :=
  (h.twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_iff hf).2
    (h.finsum_brokenTrajectorySign_smul_transport_eq_zero hf 𝔬 L)

/-- **The Morse boundary with local coefficients squares to zero**, applied to a chain. -/
@[simp]
theorem twistedMorseBoundary_twistedMorseBoundary
    (x : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundary 𝔬 L hf (hX.twistedMorseBoundary 𝔬 L hf x) = 0 :=
  LinearMap.congr_fun (h.twistedMorseBoundary_comp_twistedMorseBoundary hf 𝔬 L) x

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
