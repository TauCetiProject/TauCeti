/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Coordinate
public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Sign
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential
import TauCeti.Topology.Order.OrderClosed

/-!
# The boundary orientation of the index-two trajectory spaces

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, `𝔬 : TauCeti.MorseOrientation f X` orientations of the
unstable manifolds, and `p`, `r` critical points with `ind p = ind r + 2`. Record the broken
trajectories from `p` to `r` on countably many levels `c i` that avoid the critical values and are
dense between any two of them. The space `L(p, r)` of these records
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) is a compact space whose unbroken
trajectories form a one-manifold, and whose boundary `∂L(p, r)`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`) is collared and consists of
the concatenations `u · v` of rigid trajectories `u` from `p` to `q` and `v` from `q` to `r`, at
the critical points `q` with `ind p = ind q + 1 = ind r + 2`.

This file orients the unbroken trajectories so that the boundary orientation
(`TauCeti.HomologicalOrientation.boundary`), for which the fundamental class of `∂L(p, r)` is the
boundary of the relative fundamental class of `(L(p, r), ∂L(p, r))`, is given by the signs of the
broken trajectories: at `u · v` it is `ε(u) ε(v)` times the class of the point, where `ε(u)` and
`ε(v)` are the signs of the two rigid trajectories for `𝔬`
(`IsMorseSmale.exists_homologicalOrientation_coe_boundary_apply_eq_brokenTrajectorySign_smul`, in
the namespace `TauCeti.IsAdaptedPseudoGradient`). Up to the global sign `(-1) ^ (ind p - ind q)`,
which is `-1` here, this is the relation (5.11) of Barraud, Damian, Humilière and Oancea between
the boundary orientation of a face and the product orientation of the two factors in index
difference two, the hypothesis under which integral fundamental chains relative to the boundary
assemble into a representing chain system
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`).

## Proof

Reading the records on two levels `c j₁ > c j₂` of the family, separating the critical values
strictly between `f r` and `f p` from `f r` and `f p`, identifies `L(p, r)` with the compactified
space of trajectory pairs (`IsMorseSmale.exists_homeomorph_closure_morseTrajectoryPairs`), and
`u · v` with the pair of the level points of the middle-level points of `u` and `v`. That space is
oriented by coordinates extending the orientation of the level slice given by `𝔬`, with a local
minimum at the broken pairs of sign `1` and a local maximum at those of sign `-1`
(`IsMorseSmale.exists_isOrientingCoordinates_closure_morseTrajectoryPairs`, by which the integral
Morse boundary squares to zero). Pulled back to `L(p, r)` and then to its unbroken trajectories,
the coordinates give a homological orientation
(`TauCeti.IsOrientingCoordinates.homologicalOrientation`), whose boundary orientation is the class
of the point at an incoming end and minus that class at an outgoing end (in the namespace
`TauCeti.IsOrientingCoordinates`,
`coe_boundary_homologicalOrientation_apply_eq_localHomologyPointClass_of_isLocalMin` and
`coe_boundary_homologicalOrientation_apply_eq_neg_localHomologyPointClass_of_isLocalMax`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_homologicalOrientation_coe_boundary_apply_eq_brokenTrajectorySign_smul`: the unbroken
  index-two trajectories carry an orientation whose boundary orientation at a broken trajectory is
  its sign times the class of the point.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces, relation (5.11), and Proposition 5.2.6).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the compactified spaces of index-two
  trajectories).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient.IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (𝔬 : MorseOrientation f X) {p r : criticalPoints 𝓘(ℝ, E) f}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2)
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [ChartedSpace E₁ ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ] (hE₁ : finrank ℝ E₁ = 1)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥((range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ →
    hX.morseBrokenTrajectorySpace c p r))ᶜ)]

omit [Countable ι] in
include h hf hdense in
/-- Read on a level above the break `q`, the concatenation `u · v` of trajectories of index
difference one is the level point of the middle-level point of `u`; read on a level below `q`, it is
the level point of the middle-level point of `v`. -/
private lemma morseBrokenTrajectorySpaceComp_apply_eq_levelPoint {q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (u : hX.morseBrokenTrajectorySpace c p q) (v : hX.morseBrokenTrajectorySpace c q r)
    {j₁ j₂ : c ⁻¹' Ioo (f r) (f p)} (hq : f q ∈ Ioo (c j₂) (c j₁)) :
    ((hX.morseBrokenTrajectorySpaceComp hc p q r (u, v) : _ → M) j₁,
        (hX.morseBrokenTrajectorySpaceComp hc p q r (u, v) : _ → M) j₂) =
      (hX.levelPoint (c j₁) (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense p q) hpq u : M),
        hX.levelPoint (c j₂)
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense q r) hqr v : M)) := by
  set e₁ := h.morseBrokenTrajectorySpaceEquivSlice hf (hdense p q) hpq
  set e₂ := h.morseBrokenTrajectorySpaceEquivSlice hf (hdense q r) hqr
  rw [coe_morseBrokenTrajectorySpaceComp_apply,
    concatLevelRecords_of_lt (hq := fun i ↦ hc i q) (h := hq.2),
    concatLevelRecords_of_gt (hq := fun i ↦ hc i q) (h := hq.1), ← e₁.symm_apply_apply u,
    ← e₂.symm_apply_apply v, coe_morseBrokenTrajectorySpaceEquivSlice_symm_apply,
    coe_morseBrokenTrajectorySpaceEquivSlice_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  simp only [domRestrict_apply]

/-- **The boundary orientation of an index-two trajectory space is given by the signs of the
broken trajectories.** Under the Morse–Smale condition, let `p` and `r` be critical points with
`ind p = ind r + 2`, and `L(p, r)` the space of broken trajectories from `p` to `r`, recorded on
countably many levels avoiding the critical values and dense between them. Its unbroken
trajectories, a one-manifold, carry an orientation whose boundary orientation at the concatenation
`u · v` of rigid trajectories `u` from `p` to `q` and `v` from `q` to `r` is the sign of the broken
trajectory `u · v` for the orientations `𝔬` of the unstable manifolds, the product `ε(u) ε(v)` of
the signs of its two components, times the class of the point. -/
theorem exists_homologicalOrientation_coe_boundary_apply_eq_brokenTrajectorySign_smul :
    haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc p r
    ∃ o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ E₁ 1,
      ∀ (q : criticalPoints 𝓘(ℝ, E) f)
        (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
        (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
        (u : hX.morseBrokenTrajectorySpace c p q) (v : hX.morseBrokenTrajectorySpace c q r)
        (z : ↥((range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ →
          hX.morseBrokenTrajectorySpace c p r))ᶜ)),
        (z : hX.morseBrokenTrajectorySpace c p r) =
          hX.morseBrokenTrajectorySpaceComp hc p q r (u, v) →
        (o.boundary (F := F) hE₁
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense p r).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense p r) hind) rfl z).val =
          hX.brokenTrajectorySign 𝔬 p r
              (q, (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense p q) hpq u : M),
                (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense q r) hqr v : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set _) z).hom
              (ULift.up 1) := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc p r
  have hι := (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense p r).isOpen_compl
    |>.isOpenEmbedding_subtypeVal
  have hcol := h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense p r) hind
  rcases le_or_gt (f p) (f r) with hrp | hrp
  · -- Without a trajectory from `p` to `r`, there is nothing to orient.
    have : IsEmpty ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ :=
      ⟨fun w ↦ (hX.value_lt_of_mem_morseBrokenTrajectorySpace w.val.property).not_ge hrp⟩
    exact ⟨⟨fun w ↦ isEmptyElim w, fun {w} _ _ ↦ (IsEmpty.false w.as).elim⟩, fun q _ _ u v ↦
      (((hX.value_lt_of_mem_morseBrokenTrajectorySpace v.property).trans
        (hX.value_lt_of_mem_morseBrokenTrajectorySpace u.property)).not_ge hrp).elim⟩
  -- Two levels of the family separating the critical values between `f r` and `f p`.
  obtain ⟨c₁, c₂, hr₂, h₂₁, h₁p, hgap⟩ := hf.exists_lt_lt_forall_mem_Ioo hrp
  obtain ⟨i₁, hi₁⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range h₁p
    ((Ioo_subset_Ioo_left (hr₂.trans h₂₁).le).trans (hdense p r))
  obtain ⟨i₂, hi₂⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hr₂
    ((Ioo_subset_Ioo_right (h₂₁.trans h₁p).le).trans (hdense p r))
  set j₁ : c ⁻¹' Ioo (f r) (f p) := ⟨i₁, (hr₂.trans h₂₁).trans hi₁.1, hi₁.2⟩
  set j₂ : c ⁻¹' Ioo (f r) (f p) := ⟨i₂, hi₂.1, hi₂.2.trans (h₂₁.trans h₁p)⟩
  have hgap' (x) (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) (hxv : f x ∈ Ioo (f r) (f p)) :
      f x ∈ Ioo (c j₂) (c j₁) :=
    ⟨hi₂.2.trans (hgap x hx hxv).1, (hgap x hx hxv).2.trans hi₁.1⟩
  -- The orienting coordinates of the compactified space of pairs, read on `L(p, r)`.
  obtain ⟨Ψ, hΨ, -⟩ := h.exists_homeomorph_closure_morseTrajectoryPairs hf hc hind hgap'
  obtain ⟨U, φ, hφ, hQ⟩ := exists_isOrientingCoordinates_closure_morseTrajectoryPairs h hf 𝔬 hind
    hi₂.1 (hi₂.2.trans (h₂₁.trans hi₁.1)) hi₁.2 hgap'
  have hφL := hφ.comp Ψ.continuous Ψ.injective
  refine ⟨(hφL.comp hι.continuous hι.injective).homologicalOrientation hE₁,
    fun q hpq hqr u v z hz ↦ ?_⟩
  set e₁ := h.morseBrokenTrajectorySpaceEquivSlice hf (hdense p q) hpq
  set e₂ := h.morseBrokenTrajectorySpaceEquivSlice hf (hdense q r) hqr
  have hmem : (q, (e₁ u : M), (e₂ v : M)) ∈ hX.morseBrokenTrajectorySet p r :=
    hX.mem_morseBrokenTrajectorySet.2 ⟨hpq, hqr, (e₁ u).property, (e₂ v).property⟩
  have hq : f q ∈ Ioo (c j₂) (c j₁) := hgap' q q.property
    ⟨hX.value_lt_of_mem_morseBrokenTrajectorySpace v.property,
      hX.value_lt_of_mem_morseBrokenTrajectorySpace u.property⟩
  -- The pair read off `u · v` is the pair of level points of the middle points of `u` and `v`.
  obtain ⟨hmin, hmax⟩ := hQ (Ψ z) _ hmem <| (hΨ z).trans <| hz ▸
    morseBrokenTrajectorySpaceComp_apply_eq_levelPoint h hf hc hdense hpq hqr u v hq
  rcases h.brokenTrajectorySign_eq_one_or_eq_neg_one hf (𝔬 := 𝔬) hmem with hs | hs
  · rw [hs, one_smul]
    exact hφL.coe_boundary_homologicalOrientation_apply_eq_localHomologyPointClass_of_isLocalMin
      hE₁ hι _ hcol z ((hmin hs).comp_continuous Ψ.continuous.continuousAt)
  · rw [hs, neg_one_zsmul]
    exact hφL.coe_boundary_homologicalOrientation_apply_eq_neg_localHomologyPointClass_of_isLocalMax
      hE₁ hι _ hcol z ((hmax hs).comp_continuous Ψ.continuous.continuousAt)

end TauCeti.IsAdaptedPseudoGradient.IsMorseSmale
