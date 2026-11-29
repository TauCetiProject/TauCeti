/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary
public import TauCeti.Data.Fin.Basic
public import TauCeti.Topology.PiCurry
import TauCeti.Topology.Homeomorph.Pi

/-!
# Closures of the strata of broken Morse trajectories

A stratum of the trajectory records through a prescribed chain of critical points allows an
unbroken trajectory at each step. Its closure allows a compactified trajectory at each step.
Restriction to the levels between successive points gives the homeomorphism with the ordered
product of the compactified trajectory spaces. Thus the factors of the closure of the prescribed
stratum are the spaces in which further breaking can occur independently.

For a Morse–Smale adapted pseudo-gradient of a Morse function on a compact manifold, a
strictly descending chain and countably many regular sampled levels give this product
description. These are spaces of sampled records; no assumption says that the chosen levels
distinguish actual trajectories or their breakings. The topological product-of-closures
criterion itself does not require the Morse–Smale or countability assumptions.

The inverse homeomorphism assembles the step records into a closed embedding in the full
compactification. Its image is the closure of the prescribed stratum there.

## References

* `TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_morseBrokenTrajectoryStratum`:
  the product description for unbroken factors.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBrokenTrajectorySpace_eq_closure`:
  the identification of compactified factors with closures.
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*, Proceedings of the Freedman Fest, Geom. Topol. Monogr. 18 (2012),
  369–450, Theorem 2.3.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (m : M) → TangentSpace 𝓘(ℝ, E) m} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X}
  {k : ℕ} {x : Fin (k + 1) → M} {c : ι → ℝ}

section

variable (hX : IsAdaptedPseudoGradient f X) (hanti : Antitone (f ∘ x))
  (hc : ∀ i, c i ∈ Ioo (f (x (Fin.last k))) (f (x 0)))
  (hcx : ∀ i j, c i ≠ f (x j))

include hanti hc hcx

/-- Reindexing a stratum by the levels of its steps gives the product of the unbroken
trajectory record sets. -/
theorem morseBrokenTrajectoryStratum_eq_preimage_pi :
    hX.morseBrokenTrajectoryStratum x c =
      (piSigmaConstHomeomorph M (hanti.sigmaPreimageIooEquiv hc hcx)).symm ⁻¹'
        (univ.pi fun j : Fin k ↦ hX.morseTrajectoryRecords (x j.castSucc) (x j.succ)
          ((c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc))).domRestrict c)) := by
  let e := (piSigmaConstHomeomorph M (hanti.sigmaPreimageIooEquiv hc hcx)).symm
  obtain ⟨Φ, hΦ⟩ := hX.exists_homeomorph_morseBrokenTrajectoryStratum hc hcx
  have hcoords (u : hX.morseBrokenTrajectoryStratum x c) (j : Fin k) :
      e u.val j = (Φ u j).val := by
    funext i
    simp only [e, piSigmaConstHomeomorph_symm_apply, Antitone.sigmaPreimageIooEquiv_apply, hΦ]
  ext v
  simp only [mem_preimage, mem_univ_pi]
  constructor
  · intro hv j
    rw [hcoords ⟨v, hv⟩ j]
    exact (Φ ⟨v, hv⟩ j).property
  · intro hv
    obtain ⟨u, hu⟩ := Φ.surjective (fun j ↦ ⟨e v j, hv j⟩)
    have huv : e u.val = e v := by
      funext j
      rw [hcoords, hu]
    exact e.injective huv ▸ u.property

/-- Closure of a stratum is tested stepwise by closure of the unbroken record sets.
This criterion is topological and does not require a Morse–Smale hypothesis. -/
theorem mem_closure_morseBrokenTrajectoryStratum_iff_closure {w : ι → M} :
    w ∈ closure (hX.morseBrokenTrajectoryStratum x c) ↔
      ∀ j : Fin k, (fun i : c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc)) ↦ w i) ∈
        closure (hX.morseTrajectoryRecords (x j.castSucc) (x j.succ)
          ((c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc))).domRestrict c)) := by
  let e := (piSigmaConstHomeomorph M (hanti.sigmaPreimageIooEquiv hc hcx)).symm
  have hcoords (j : Fin k) : e w j =
      fun i : c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc)) ↦ w i := by
    funext i
    simp only [e, piSigmaConstHomeomorph_symm_apply, Antitone.sigmaPreimageIooEquiv_apply]
  rw [morseBrokenTrajectoryStratum_eq_preimage_pi hX hanti hc hcx, ← e.preimage_closure,
    mem_preimage, closure_pi_set, mem_univ_pi]
  simp only [hcoords]

end

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hanti : StrictAnti (f ∘ x))
  (hc : ∀ i, c i ∈ Ioo (f (x (Fin.last k))) (f (x 0)))
  (hcx : ∀ i j, c i ≠ f (x j)) [Countable ι]
  (hreg : ∀ i (y : criticalPoints 𝓘(ℝ, E) f), c i ≠ f y)

include h hf hanti hc hcx hreg

/-- A record lies in the closure of the prescribed stratum if and only if each restriction to
the levels of a step is a compactified trajectory record for that step. -/
theorem mem_closure_morseBrokenTrajectoryStratum_iff {w : ι → M} :
    w ∈ closure (hX.morseBrokenTrajectoryStratum x c) ↔
      ∀ j : Fin k, (fun i : c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc)) ↦ w i) ∈
        hX.morseBrokenTrajectorySpace c (x j.castSucc) (x j.succ) := by
  rw [mem_closure_morseBrokenTrajectoryStratum_iff_closure hX hanti.antitone hc hcx]
  refine forall_congr' fun j ↦ ?_
  have hne : x j.castSucc ≠ x j.succ :=
    (hanti (Fin.castSucc_lt_succ (i := j))).ne' ∘ congrArg f
  rw [h.morseBrokenTrajectorySpace_eq_closure hf hreg hne]

/-- The closure of a stratum is homeomorphic to the ordered product of the compactified
trajectory spaces of its successive steps. The forward map reads each factor on the levels
between its two endpoints. -/
noncomputable def closureMorseBrokenTrajectoryStratumHomeomorph
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (hanti : StrictAnti (f ∘ x))
    (hc : ∀ i, c i ∈ Ioo (f (x (Fin.last k))) (f (x 0)))
    (hcx : ∀ i j, c i ≠ f (x j))
    (hreg : ∀ i (y : criticalPoints 𝓘(ℝ, E) f), c i ≠ f y) :
    closure (hX.morseBrokenTrajectoryStratum x c) ≃ₜ
      ((j : Fin k) → hX.morseBrokenTrajectorySpace c (x j.castSucc) (x j.succ)) := by
  let e := (piSigmaConstHomeomorph M (hanti.antitone.sigmaPreimageIooEquiv hc hcx)).symm
  have hcoords (v : ι → M) (j : Fin k) : e v j =
      fun i : c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc)) ↦ v i := by
    funext i
    simp only [e, piSigmaConstHomeomorph_symm_apply, Antitone.sigmaPreimageIooEquiv_apply]
  have he : closure (hX.morseBrokenTrajectoryStratum x c) =
      e ⁻¹' (univ.pi fun j : Fin k ↦
        hX.morseBrokenTrajectorySpace c (x j.castSucc) (x j.succ)) := by
    ext v
    simpa only [mem_preimage, mem_univ_pi, hcoords] using
      h.mem_closure_morseBrokenTrajectoryStratum_iff hf hanti hc hcx hreg (w := v)
  exact (e.sets he).trans (Homeomorph.Set.univPi _)

/-- The homeomorphism restricts the record to the levels of the given step. -/
@[simp]
theorem val_closureMorseBrokenTrajectoryStratumHomeomorph_apply
    (w : closure (hX.morseBrokenTrajectoryStratum x c)) (j : Fin k)
    (i : c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc))) :
    ((closureMorseBrokenTrajectoryStratumHomeomorph h hf hanti hc hcx hreg) w j).val i =
      w.val i := by
  simp [closureMorseBrokenTrajectoryStratumHomeomorph, piSigmaConstHomeomorph_symm_apply]

/-- Evaluating the inverse homeomorphism on a level of a step recovers that factor. -/
@[simp]
theorem val_closureMorseBrokenTrajectoryStratumHomeomorph_symm_apply
    (v : (j : Fin k) → hX.morseBrokenTrajectorySpace c (x j.castSucc) (x j.succ))
    (j : Fin k) (i : c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc))) :
    ((closureMorseBrokenTrajectoryStratumHomeomorph h hf hanti hc hcx hreg).symm v).val i =
      (v j).val i := by
  let e := closureMorseBrokenTrajectoryStratumHomeomorph h hf hanti hc hcx hreg
  have he := val_closureMorseBrokenTrajectoryStratumHomeomorph_apply h hf hanti hc hcx hreg
    (e.symm v) j i
  rw [e.apply_symm_apply v] at he
  exact he.symm

variable (hx : ∀ j, x j ∈ criticalPoints 𝓘(ℝ, E) f)

omit hcx
include hx

/-- The prescribed stratum closes inside the compactification of the trajectories joining
the first and last points of the chain, including a chain with no steps. -/
theorem closure_morseBrokenTrajectoryStratum_subset :
    closure (hX.morseBrokenTrajectoryStratum x c) ⊆
      hX.morseBrokenTrajectoryRecords (x 0) (x (Fin.last k)) c := by
  have hsubset : hX.morseBrokenTrajectoryStratum x c ⊆
      hX.morseBrokenTrajectoryRecords (x 0) (x (Fin.last k)) c := by
    rw [hX.morseBrokenTrajectoryRecords_eq_iUnion]
    exact subset_iUnion_of_subset k (subset_iUnion_of_subset x (subset_iUnion_of_subset
      ⟨rfl, rfl, fun j ↦ mem_criticalPoints_iff_mfderiv_eq_zero.1 (hx j),
        fun j ↦ (hanti (Fin.castSucc_lt_succ (i := j))).ne' ∘ congrArg f⟩ Subset.rfl))
  by_cases hk : k = 0
  · subst k
    have : IsEmpty ι := ⟨fun i ↦ lt_irrefl _ ((hc i).1.trans (hc i).2)⟩
    have hstratum : hX.morseBrokenTrajectoryStratum x c = univ := by
      ext w
      simp only [mem_morseBrokenTrajectoryStratum, mem_univ, iff_true]
      exact ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ isEmptyElim i⟩
    simpa only [hstratum, closure_univ] using hsubset
  have hend : x 0 ≠ x (Fin.last k) := by
    intro heq
    exact hk (Fin.last_eq_zero_iff.mp (hanti.injective (congrArg f heq)).symm)
  have hregular (i : ι) (y : M) (hy : f y = c i) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0 := fun hzero ↦
    hreg i ⟨y, mem_criticalPoints_iff_mfderiv_eq_zero.2 hzero⟩ hy.symm
  have hclosed : IsClosed (hX.morseBrokenTrajectoryRecords (x 0) (x (Fin.last k)) c) := by
    rw [← h.closure_morseTrajectoryRecords hf hend hregular hc]
    exact isClosed_closure
  exact closure_minimal hsubset hclosed

/-- Concatenating the compactified step records of a chain gives a record in the full
compactification with the same first and last endpoints. -/
noncomputable def morseBrokenTrajectoryStratumConcat :
    C(((j : Fin k) → hX.morseBrokenTrajectorySpace c (x j.castSucc) (x j.succ)),
      hX.morseBrokenTrajectoryRecords (x 0) (x (Fin.last k)) c) :=
  (ContinuousMap.inclusion
    (h.closure_morseBrokenTrajectoryStratum_subset hf hanti hc hreg hx)).comp
      (closureMorseBrokenTrajectoryStratumHomeomorph h hf hanti hc
        (fun i j ↦ hreg i ⟨x j, hx j⟩) hreg).symm

/-- Concatenation is the inverse product homeomorphism followed by the closed inclusion. -/
theorem coe_morseBrokenTrajectoryStratumConcat :
    ⇑(morseBrokenTrajectoryStratumConcat h hf hanti hc hreg hx) =
      inclusion (h.closure_morseBrokenTrajectoryStratum_subset hf hanti hc hreg hx) ∘
        (closureMorseBrokenTrajectoryStratumHomeomorph h hf hanti hc
          (fun i j ↦ hreg i ⟨x j, hx j⟩) hreg).symm :=
  (rfl)

/-- Restriction of a concatenated record to the levels of a step recovers that factor. -/
@[simp]
theorem val_morseBrokenTrajectoryStratumConcat_apply
    (v : (j : Fin k) → hX.morseBrokenTrajectorySpace c (x j.castSucc) (x j.succ))
    (j : Fin k) (i : c ⁻¹' Ioo (f (x j.succ)) (f (x j.castSucc))) :
    (morseBrokenTrajectoryStratumConcat h hf hanti hc hreg hx v).val i = (v j).val i := by
  simp only [coe_morseBrokenTrajectoryStratumConcat, Function.comp_apply, coe_inclusion]
  exact val_closureMorseBrokenTrajectoryStratumHomeomorph_symm_apply h hf hanti hc
    (fun i j ↦ hreg i ⟨x j, hx j⟩) hreg v j i

omit hanti hc hx in
/-- For a chain with two steps, restriction to the endpoint levels identifies stratum
concatenation with the boundary-face composition of its two factors. -/
theorem val_morseBrokenTrajectoryStratumConcat_two {x : Fin 3 → M}
    (hanti : StrictAnti (f ∘ x))
    (hc : ∀ i, c i ∈ Ioo (f (x 2)) (f (x 0)))
    (hx : ∀ j, x j ∈ criticalPoints 𝓘(ℝ, E) f)
    (v : (j : Fin 2) → hX.morseBrokenTrajectorySpace c (x j.castSucc) (x j.succ)) :
    (fun i : c ⁻¹' Ioo (f (x 2)) (f (x 0)) ↦
      (morseBrokenTrajectoryStratumConcat h hf hanti hc hreg hx v).val i.val) =
        (hX.morseBrokenTrajectorySpaceComp hreg ⟨x 0, hx 0⟩ ⟨x 1, hx 1⟩
          ⟨x 2, hx 2⟩ (v 0, v 1)).val := by
  funext i
  rw [coe_morseBrokenTrajectorySpaceComp_apply]
  rcases (hreg i ⟨x 1, hx 1⟩).lt_or_gt with hi | hi
  · rw [concatLevelRecords_of_gt _ _ _ hi]
    exact val_morseBrokenTrajectoryStratumConcat_apply h hf hanti hc hreg hx v 1
      ⟨i.val, i.property.1, hi⟩
  · rw [concatLevelRecords_of_lt _ _ _ hi]
    exact val_morseBrokenTrajectoryStratumConcat_apply h hf hanti hc hreg hx v 0
      ⟨i.val, hi, i.property.2⟩

/-- The range of concatenation in the full compactification is the closure of the
prescribed stratum. -/
theorem range_morseBrokenTrajectoryStratumConcat :
    range (morseBrokenTrajectoryStratumConcat h hf hanti hc hreg hx) =
      closure (Subtype.val ⁻¹' hX.morseBrokenTrajectoryStratum x c) := by
  let e := closureMorseBrokenTrajectoryStratumHomeomorph h hf hanti hc
    (fun i j ↦ hreg i ⟨x j, hx j⟩) hreg
  rw [coe_morseBrokenTrajectoryStratumConcat, e.symm.surjective.range_comp, range_inclusion]
  have hstratum := subset_closure.trans
    (h.closure_morseBrokenTrajectoryStratum_subset hf hanti hc hreg hx)
  ext w
  rw [closure_subtype, Set.image_preimage_eq_inter_range, Subtype.range_coe,
    Set.inter_eq_left.mpr hstratum]
  rfl

/-- Concatenating the compactified steps embeds their product as the closure of the prescribed
stratum. -/
theorem isClosedEmbedding_morseBrokenTrajectoryStratumConcat :
    IsClosedEmbedding (morseBrokenTrajectoryStratumConcat h hf hanti hc hreg hx) := by
  rw [coe_morseBrokenTrajectoryStratumConcat]
  exact (IsClosedEmbedding.inclusion _
    (isClosed_closure.preimage continuous_subtypeVal)).comp
      (closureMorseBrokenTrajectoryStratumHomeomorph h hf hanti hc
        (fun i j ↦ hreg i ⟨x j, hx j⟩) hreg).symm.isClosedEmbedding

end IsMorseSmale

end TauCeti.IsAdaptedPseudoGradient
