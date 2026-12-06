/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.StarConvex
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DisjointUnion
public import TauCeti.Geometry.Manifold.MayerVietoris
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset

/-!
# Poincaré duality

Let `M` be an oriented boundaryless Hausdorff σ-compact smooth manifold of finite dimension
`n = k + l`; `M` need not be compact. The Poincaré pairing
`H^k_dR(M) → (H^l_c(M))^*`, `[φ] ↦ ([ψ] ↦ ∫_M φ ∧ ψ)` (`TauCeti.poincarePairing`), is a linear
isomorphism (`TauCeti.bijective_poincarePairing`).

The proof is Mayer–Vietoris induction over convex chart domains
(`TauCeti.mayerVietoris_induction_extChartAt`), applied to the property of an open subset that the
pairing is bijective on it in all complementary degrees:

* it holds on the empty set, a union of the empty family;
* on a convex chart domain `(chartAt H x).source ∩ (extChartAt I x)⁻¹' C`, the extended chart is
  a diffeomorphism onto `C ∩ interior (range I)` (all points of `M` being interior points), an
  open convex subset of the model space, on which duality holds
  (`StarConvex.bijective_poincarePairing`); duality transfers along diffeomorphisms
  preserving orientation (`TauCeti.bijective_poincarePairing_iff_of_diffeomorph`), since they
  intertwine the pairings (`TauCeti.poincarePairing_map_map`);
* it passes from `U`, `V` and `U ∩ V` to `U ∪ V` by the five lemma
  (`TauCeti.bijective_poincarePairing_sup`), and to countable disjoint unions
  (`TauCeti.bijective_poincarePairing_iSup_of_pairwise_disjoint`).

## Main results

* `TauCeti.poincarePairing_map_map`: an orientation-preserving diffeomorphism intertwines the
  Poincaré pairings.
* `TauCeti.bijective_poincarePairing_iff_of_diffeomorph`: duality holds on `M` exactly when it
  holds on an orientation-preservingly diffeomorphic manifold.
* `TauCeti.bijective_poincarePairing`: **Poincaré duality**, `H^k_dR(M) ≃ (H^l_c(M))^*`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5 (Poincaré duality
  by Mayer–Vietoris induction).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Problems 18-6 to 18-8 (Poincaré
  duality for de Rham cohomology).
-/

public section

noncomputable section

open Set Function TopologicalSpace Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] {k l : ℕ}
  {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
  [SigmaCompactSpace N]

/-- **Naturality of the Poincaré pairing.** An orientation-preserving diffeomorphism `Φ : M ≃ N`
intertwines the Poincaré pairings: `⟨Φ^* x, Φ^* y⟩_M = ⟨x, y⟩_N`. -/
theorem poincarePairing_map_map (o : Manifold.Orientation I M (Fin (k + l)))
    (o' : Manifold.Orientation J N (Fin (k + l))) (Φ : M ≃ₘ⟮I, J⟯ N)
    (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x) (x : deRhamCohomology J N k)
    (y : compactlySupportedDeRhamCohomology J N l) :
    poincarePairing I M o (deRhamCohomology.map Φ Φ.contMDiff k x)
        (compactlySupportedDeRhamCohomology.map Φ Φ.contMDiff
          (by simpa only [Diffeomorph.coe_toHomeomorph] using Φ.toHomeomorph.isProperMap) l y) =
      poincarePairing J N o' x y := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J k x
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective J l y
  rw [deRhamCohomology.map_mk, compactlySupportedDeRhamCohomology.map_mk, poincarePairing_mk,
    poincarePairing_mk, closedForms.coe_mpullback,
    compactlySupportedClosedForms.coe_mpullback, ← SmoothForm.coe_wedge,
    ← SmoothForm.mpullback_wedge, SmoothForm.coe_mpullback, SmoothForm.coe_wedge]
  simpa only [Diffeomorph.coe_toHomeomorph] using
    Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
      hΦ (fun y _ ↦ ⟨Φ.symm y, Φ.apply_symm_apply y⟩)

/-- **Poincaré duality is invariant under orientation-preserving diffeomorphisms.** If
`Φ : M ≃ N` preserves the orientations `o` of `M` and `o'` of `N`, the Poincaré pairing of `M` is
bijective exactly when that of `N` is. -/
theorem bijective_poincarePairing_iff_of_diffeomorph
    (o : Manifold.Orientation I M (Fin (k + l))) (o' : Manifold.Orientation J N (Fin (k + l)))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x) :
    Bijective (poincarePairing I M o) ↔ Bijective (poincarePairing J N o') := by
  set eA := deRhamCohomology.equivOfDiffeomorph Φ k with heA
  set eC := compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ l with heC
  have key : ⇑(poincarePairing I M o) =
      ⇑eC.symm.dualMap ∘ ⇑(poincarePairing J N o') ∘ ⇑eA.symm := by
    funext x
    refine LinearMap.ext fun y ↦ ?_
    rw [comp_apply, comp_apply, LinearEquiv.dualMap_apply, ← eA.apply_symm_apply x,
      ← eC.apply_symm_apply y, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, heA,
      heC, deRhamCohomology.equivOfDiffeomorph_apply,
      compactlySupportedDeRhamCohomology.equivOfDiffeomorph_apply]
    exact poincarePairing_map_map o o' Φ hΦ _ _
  rw [key, EquivLike.comp_bijective, EquivLike.bijective_comp]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The extended chart at `x` restricts to a diffeomorphism from the
open subset `(chartAt H x).source ∩ (extChartAt I x)⁻¹' C` of `M` onto an open subset `C` of the
model space contained in the target of the chart. -/
private def extChartAtRestrictDiffeomorph (x : M)
    {U : Opens M} {C : Opens E} (hC : (C : Set E) ⊆ (extChartAt I x).target)
    (hU : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) :
    U ≃ₘ⟮I, 𝓘(ℝ, E)⟯ C where
  toFun p := ⟨extChartAt I x p, by
    have h : (p : M) ∈ (U : Set M) := p.property
    rw [hU] at h
    exact h.2⟩
  invFun z := ⟨(extChartAt I x).symm z, by
    have h := (extChartAt I x).map_target (hC z.property)
    rw [extChartAt_source] at h
    rw [← SetLike.mem_coe, hU]
    refine ⟨h, ?_⟩
    rw [mem_preimage, (extChartAt I x).right_inv (hC z.property)]
    exact z.property⟩
  left_inv p := Subtype.ext <| (extChartAt I x).left_inv (by
    have h : (p : M) ∈ (U : Set M) := p.property
    rw [hU] at h
    rw [extChartAt_source]
    exact h.1)
  right_inv z := Subtype.ext <| (extChartAt I x).right_inv (hC z.property)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff C _).mp
    ((contMDiffOn_extChartAt (x := x)).comp_contMDiff contMDiff_subtypeVal fun p ↦ by
      have h : (p : M) ∈ (U : Set M) := p.property
      rw [hU] at h
      exact h.1)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).mp
    ((contMDiffOn_extChartAt_symm x).comp_contMDiff contMDiff_subtypeVal fun z ↦ hC z.property)

omit [SigmaCompactSpace M] in
/-- **Poincaré duality on a convex chart domain.** On an oriented boundaryless manifold, the
Poincaré pairing is bijective on a nonempty open subset
`(chartAt H x).source ∩ (extChartAt I x)⁻¹' C` for a convex open `C` with `C ∩ range I` in the
target of the chart. -/
private theorem bijective_poincarePairing_of_convex_chart
    (o : Manifold.Orientation I M (Fin (k + l))) (x : M) {C : Set E} {U : Opens M}
    (hC : IsOpen C) (hCc : Convex ℝ C) (hCt : C ∩ range I ⊆ (extChartAt I x).target)
    (hU : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) (hne : (U : Set M).Nonempty)
    [SigmaCompactSpace U] : Bijective (poincarePairing I U (o.restrict U)) := by
  -- Shrink `C` to the interior of the range of `I`, which contains the chart image of `U`.
  let C' : Opens E := ⟨C ∩ interior (range I), hC.inter isOpen_interior⟩
  have hC' : (C' : Set E) ⊆ (extChartAt I x).target :=
    fun z hz ↦ hCt ⟨hz.1, interior_subset hz.2⟩
  have hint : ∀ y ∈ (chartAt H x).source, extChartAt I x y ∈ interior (range I) := fun y hy ↦
    interior_mono (extChartAt_target_subset_range x)
      ((I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hy).mp
        BoundarylessManifold.isInteriorPoint)
  have hU' : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C' := by
    rw [hU]
    ext y
    exact ⟨fun hy ↦ ⟨hy.1, hy.2, hint y hy.1⟩, fun hy ↦ ⟨hy.1, hy.2.1⟩⟩
  obtain ⟨y, hy⟩ := hne
  rw [hU'] at hy
  -- Transport the duality of the convex set `C'` along the chart.
  let Ψ := extChartAtRestrictDiffeomorph x hC' hU'
  have hdf : ∀ z, (mfderiv 𝓘(ℝ, E) I Ψ.symm z).IsInvertible :=
    Ψ.symm.isLocalDiffeomorph.isInvertible_mfderiv (by simp)
  let oC := (o.restrict U).pullback (Ψ.symm.contMDiff.of_le (by simp)) hdf (o.restrict U).card_eq
  exact (bijective_poincarePairing_iff_of_diffeomorph oC (o.restrict U) Ψ.symm
    (Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _)).mp
    (((hCc.inter I.convex_range.interior).starConvex hy.2).bijective_poincarePairing hy.2 oC)

/-- **Poincaré duality.** On an oriented boundaryless Hausdorff σ-compact smooth manifold `M` of
finite dimension `k + l`, with no compactness hypothesis, the Poincaré pairing
`H^k_dR(M) → (H^l_c(M))^*`, `[φ] ↦ ([ψ] ↦ ∫_M φ ∧ ψ)`, is a linear isomorphism. -/
theorem bijective_poincarePairing (o : Manifold.Orientation I M (Fin (k + l))) :
    Bijective (poincarePairing I M o) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : SecondCountableTopology H := I.secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- Duality on an open subset, in all complementary degrees.
  let P : Opens M → Prop := fun U ↦ ∀ k' l' (h : k' + l' = k + l),
    Bijective (poincarePairing (k := k') (l := l') I U
      ((o.reindex (finCongr h.symm)).restrict U))
  have hP : ∀ U, P U := by
    refine mayerVietoris_induction_extChartAt I P ?_ ?_ ?_ ?_
    · -- The empty set is the union of the empty family.
      intro k' l' h
      have h₀ := bijective_poincarePairing_iSup_of_pairwise_disjoint
        (s := fun i : Empty ↦ i.elim) (o.reindex (finCongr h.symm)) (fun i ↦ i.elim)
        (fun i ↦ i.elim)
      rwa [iSup_of_empty] at h₀
    · exact fun x C U hC hCc hCt hU hne k' l' h ↦
        bijective_poincarePairing_of_convex_chart (o.reindex (finCongr h.symm)) x hC hCc hCt hU hne
    · exact fun U V hU hV hUV ↦ bijective_poincarePairing_sup o hU hV hUV
    · intro s hs hsP k' l' h
      exact bijective_poincarePairing_iSup_of_pairwise_disjoint _ (fun i j hij ↦ hs i j hij)
        fun i ↦ hsP i k' l' h
  have h := hP ⊤ k l rfl
  simp only [finCongr_refl, Manifold.Orientation.reindex_refl] at h
  exact (bijective_poincarePairing_iff_of_diffeomorph (o.restrict ⊤) o (Diffeomorph.ofTop ⊤ rfl)
    fun x ↦ by
      rw [Diffeomorph.coe_ofTop]
      exact o.isOrientationPreservingAt_restrict ⊤ x).mp h

end TauCeti
