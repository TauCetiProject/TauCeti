/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.AttachedToBase
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
public import TauCeti.Topology.Order.Sublevel
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Disc
import TauCeti.Geometry.Manifold.Morse.Stable.MorseChart

/-!
# The Latour cells carry the homology of a fibration across a critical level

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient,
and `p : T ⟶ M` a Serre fibration. Pulling `p` back along the end point map `Ū(x) → M` of the Latour
cell of a critical point `x` gives a fibration over `Ū(x)`, whose total space consists of the pairs
of a broken half-trajectory leaving `x` and a point of `T` over its end. For every value `a` and all
small `ε > 0`, the projections of these spaces to `T`, taken relative to the parts over
`{f ≤ a - ε}`, exhibit

`Hₖ(p⁻¹{f ≤ a + ε}, p⁻¹{f ≤ a - ε})`

as the coproduct, over the critical points `x` on the level `a`, of the relative homology of the
pullbacks to the `Ū(x)`
(`exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap` in
`TauCeti.IsAdaptedPseudoGradient`). For a given `ε` it is enough that `p` is a Serre fibration over
`{f ≤ a + ε}`, which covers fibrations over a region of `M` only.

`TauCeti.IsMorse.exists_singularHomology_sublevelPair_comp_iso_sigma` computes the same group from
the fibres of `p` over the critical points. Here the splitting is induced by maps out of the Latour
cells. These are the spaces whose fundamental classes define the DG Morse complex, so this is the
form in which the homology of `T` across a critical level compares with that complex.

For the proof, the lower sublevel with the cells of Morse charts attached is a deformation retract
of the upper one, and each of these cells is also the single cell of a Latour cell relative to its
lower part (`TauCeti.IsAdaptedPseudoGradient.exists_relCWComplex_morseLatourCell`). Both complexes
are attached along their bases, so both homologies are computed by the pullback of `p` over the same
disc (`TauCeti.TopCat.nonempty_isColimit_cofan_singularHomologyMap_pullbackPreimagePairMap`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellEndpoint`: the end point map `Ū(x) ⟶ M`.
* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellPullbackPairMap`: the projection from the pullback
  of `p` to a Latour cell, relative to its part over a sublevel, to a sublevel pair of `f ∘ p`.

## Main results

* `exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap` in
  `TauCeti.IsAdaptedPseudoGradient`: the homology of a Serre fibration across a critical level is
  the coproduct of that of its pullbacks to the Latour cells of the level.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (the fibration theorem).
-/

public section

noncomputable section

open CategoryTheory Function Limits Metric Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX : IsAdaptedPseudoGradient f X) {ι : Type u}

/-! ### Morse charts at the critical points of a level -/

/-- **Simultaneous charts at the critical points of a level.** At the critical points on the level
`a` there are normalized Morse charts `ψ x` with disjoint sources, and a width `δ > 0`, such that
the band `f⁻¹[a - δ, a + δ]` has no other critical points, the part of `W^u(x)` above the level
`a - δ` is a disc in the chart `ψ x`, and the half-trajectories of the boundary of the Latour cell
of `x` end at or below this level. -/
private theorem exists_charts_criticalPoints_inter_level (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (a : ℝ) :
    ∃ (ψ : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →
        PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞) (δ : ℝ),
      0 < δ ∧ Pairwise (Disjoint on fun x ↦ (ψ x).source) ∧
      criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc (a - δ) (a + δ) ⊆ ⋃ x, (ψ x).source ∧
      ∀ x, (∀ y ∈ (ψ x).source, f y = a +
          ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) * ψ x y i ^ 2) ∧
        closedBall 0 √(2 * δ) ⊆ (ψ x).target ∧
        (∀ y, (y ∈ hX.flow.unstableSet x ∧ a - δ < f y) ↔ y ∈ (ψ x).source ∧
          ‖ψ x y‖ ^ 2 < δ ∧ ∀ j : Fin (Module.finrank ℝ E),
            manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → ψ x y j = 0) ∧
        ∀ w ∈ hX.morseLatourCellBoundary c x,
          f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a - δ := by
  have hfin := hf.finite_criticalPoints
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  choose ψ hxs hsU _ hnf δ₀ hδ₀ hψ using fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) ↦
    hX.exists_normalizedChart_mem_unstableSet_iff hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property.1) ((hU x).2.mem_nhds (hU x).1)
  have : Finite ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) := (hfin.inter_of_left _).to_subtype
  -- Take `δ` below all the widths of the charts and the distance to the other critical values.
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ x, δ ≤ δ₀ x) ∧
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ a → δ < |f y - a| := by
    refine (Filter.eventually_all.2 fun x ↦ ?_).and ((Filter.eventually_all_finite hfin).2
      fun y _ ↦ Filter.eventually_imp_distrib_left.2 fun hy ↦ ?_)
    · exact nhdsWithin_le_nhds (Iic_mem_nhds (hδ₀ x))
    · exact nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hy)))
  obtain ⟨δ, ⟨hδ, hgap⟩, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ψ, δ, hδ0, fun x y hxy ↦ (hdisj x.property.1 y.property.1
    (Subtype.coe_ne_coe.2 hxy)).mono (hsU x) (hsU y), fun y ⟨hy, hya⟩ ↦ ?_, fun x ↦ ?_⟩
  · have : f y = a := by
      by_contra h
      exact (hgap y hy h).not_ge (abs_le.2 ⟨by linarith [hya.1], by linarith [hya.2]⟩)
    exact mem_iUnion.2 ⟨⟨y, hy, this⟩, hxs _⟩
  · have hxa : f x = a := x.property.2
    refine ⟨by simpa only [hxa] using hnf x, (hψ x δ (hδ x)).1,
      by simpa only [hxa] using (hψ x δ (hδ x)).2, fun w hw ↦ ?_⟩
    -- A broken half-trajectory ends below a critical point of a lower level.
    obtain ⟨z, u, v, -, rfl⟩ := hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc
      (x := ⟨x, x.property.1⟩) hw
    rw [fst_morseLatourCellComp]
    have hz : f z < f x := value_lt_of_mem_morseBrokenTrajectorySpace u.property
    have hv := hX.value_fst_le_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 v.property)
    have := hgap z z.property (hxa ▸ hz.ne)
    rw [abs_of_neg (by linarith)] at this
    linarith

/-! ### The splitting across a critical level -/

variable (c : ι → ℝ) {T : TopCat.{u}} (p : T ⟶ TopCat.of M)

/-- **The end point map of a Latour cell**, sending a broken half-trajectory leaving `x` to its end
point in `M`. -/
def morseLatourCellEndpoint (x : M) :
    TopCat.of (hX.morseLatourCell c x) ⟶ TopCat.of M :=
  TopCat.ofHom ⟨fun w ↦ (w : M × (c ⁻¹' Iio (f x) → M)).1, by fun_prop⟩

@[simp]
lemma morseLatourCellEndpoint_apply (x : M) (w : hX.morseLatourCell c x) :
    hX.morseLatourCellEndpoint c x w = (w : M × (c ⁻¹' Iio (f x) → M)).1 := (rfl)

/-- **The projection from the pullback of a fibration to a Latour cell, as a map of pairs.** Let
`a ≤ b` with `f x ≤ b`. The pullback of `p : T ⟶ M` along the end point map of the Latour cell of
`x` consists of the pairs `(w, t)` of a broken half-trajectory `w` leaving `x` and a point `t` over
its end. The projection `(w, t) ↦ t` maps it to the part of `T` over `{f ≤ b}`, and maps the pairs
with `w` ending in `{f ≤ a}` to the part over `{f ≤ a}`. -/
def morseLatourCellPullbackPairMap {x : M} {a b : ℝ} (hab : a ≤ b) (hxb : f x ≤ b) :
    TopPair.ofSubset (TopCat.pullbackFst (hX.morseLatourCellEndpoint c x) p ⁻¹'
        {w | f (hX.morseLatourCellEndpoint c x w) ≤ a}) ⟶ sublevelPair (f ∘ p) hab :=
  TopCat.pullbackPreimagePairMap p (hX.morseLatourCellEndpoint c x) (sublevel_mono f hab)
    (fun w ↦ (hX.value_fst_le_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 w.property)).trans hxb) fun _ hw ↦ hw

/-- The projection from the pullback to a Latour cell sends `(w, t)` to `t`. -/
lemma coe_morseLatourCellPullbackPairMap_fst_apply {x : M} {a b : ℝ} (hab : a ≤ b) (hxb : f x ≤ b)
    (y : {y : hX.morseLatourCell c x × T // hX.morseLatourCellEndpoint c x y.1 = p y.2}) :
    (ConcreteCategory.hom (Y := TopCat.of {t : T | (f ∘ p) t ≤ b})
      (TopPair.Hom.fst (hX.morseLatourCellPullbackPairMap c p hab hxb)) y).val = y.val.2 :=
  TopCat.coe_pullbackPreimagePairMap_fst_apply _ _ _ _ _

/-- **The Latour cells carry the homology of a fibration across a critical level.** Let `f` be a
Morse function on a compact manifold `M` with an adapted pseudo-gradient, and let the levels `c`
avoid the critical values. For every value `a` there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and
every map `p : T ⟶ M` whose restriction over `{f ≤ a + ε}` is a Serre fibration, the projections to
`T` from the pullbacks of `p` to the Latour cells of the critical points on the level `a`, relative
to their parts ending in `{f ≤ a - ε}`, exhibit `Hₖ(p⁻¹{f ≤ a + ε}, p⁻¹{f ≤ a - ε}; R)` as the
coproduct of the relative homology of these pullbacks. The width `ε₀` does not depend on `p`. -/
theorem exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (a : ℝ) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε ≤ ε₀ → ∀ {T : TopCat.{u}} (p : T ⟶ TopCat.of M),
      TopCat.serreFibrations (TopCat.ofHom (p.hom.restrictPreimage {m | f m ≤ a + ε})) →
      ∀ (R : Type u) [Ring R] (k : ℕ),
        Nonempty (IsColimit (Cofan.mk
          ((sublevelPair (f ∘ p) (a := a - ε) (b := a + ε) (by linarith)).singularHomology
            (ModuleCat.of R R) k)
          fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) ↦
            TopPair.singularHomologyMap (hX.morseLatourCellPullbackPairMap c p (x := x)
              (a := a - ε) (b := a + ε) (by linarith) (by rw [x.property.2]; linarith))
              (ModuleCat.of R R) k)) := by
  obtain ⟨ψ, δ, hδ, hdisj, hcrit, h⟩ := hX.exists_charts_criticalPoints_inter_level hf hc a
  refine ⟨δ / 2, half_pos hδ, fun ε hε hεδ T p hp R _ k ↦ ?_⟩
  have hlt : ε < δ := by linarith
  let φ (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a})) := (ψ x).toOpenPartialHomeomorph
  let ind (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a})) := manifoldMorseIndex 𝓘(ℝ, E) f x
  have hfc := hf.contMDiff.continuous
  have hk (x) : ind x ≤ Module.finrank ℝ E := manifoldMorseIndex_le_finrank
  have hball (x) : closedBall 0 √(2 * ε) ⊆ (ψ x).target :=
    (closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans (h x).2.1
  have hdisc (x) : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), ind x ≤ j.val → y j = 0}
      ⊆ (φ x).target :=
    inter_subset_left.trans
      ((closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans (hball x))
  have : Finite ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) :=
    (hf.finite_criticalPoints.inter_of_left _).to_subtype
  let := morseRelCWComplex hfc φ hdisj ind hk hε hdisc fun x ↦ (h x).1
  have := finite_morseRelCWComplex hfc φ hdisj ind hk hε hdisc fun x ↦ (h x).1
  have hCA := sublevel_union_cells_subset_sublevel φ hk hε hdisc fun x ↦ (h x).1
  -- The upper sublevel deforms onto the lower one with the cells of the charts attached.
  obtain ⟨r, -, ⟨G⟩⟩ := exists_sublevel_union_cells_deformation hf.contMDiff ψ hdisj ind hball
    (fun x ↦ (h x).1) (isClosed_Icc.preimage hfc).isCompact
    ((inter_subset_inter_right _ (preimage_mono (Icc_subset_Icc (by linarith) (by linarith)))).trans
      hcrit)
  let e := ((Equiv.sigmaCongrRight fun m ↦ morseRelCWComplexCellEquiv hfc φ hdisj ind hk hε hdisc
    (fun x ↦ (h x).1) m).trans (Equiv.sigmaFiberEquiv ind)).symm
  -- Each leg is the projection `TopCat.pullbackPreimagePairMap` from the pullback to a Latour cell.
  simp only [morseLatourCellPullbackPairMap]
  refine TopCat.nonempty_isColimit_cofan_singularHomologyMap_pullbackPreimagePairMap (p := p)
    (fun m j ↦ (cellFrontier_morseRelCWComplex_subset hfc φ hdisj ind hk hε hdisc
      (fun x ↦ (h x).1) m j).trans fun _ ↦ le_of_eq) hCA hp R
    (fun m ↦ TopCat.isZero_singularHomology_preimage_of_homotopyRel hp hCA G.symm
      (fun y ↦ (r y).property.2) (ModuleCat.of R R) m) e
    (fun x ↦ hX.morseLatourCellEndpoint c x) _ (fun _ _ hw ↦ hw) (fun x ↦ ?_) k
  -- The Latour cell of `x` is its lower part with one disc, over the cell of the chart at `x`.
  obtain ⟨cw, -, hfr, j, hj, hz⟩ := hX.exists_relCWComplex_morseLatourCell (φ x) (hk x)
    x.property.1 x.property.2 ((ball_subset_closedBall.trans (closedBall_subset_closedBall
      (Real.sqrt_le_sqrt (by linarith)))).trans (h x).2.1) (h x).2.2.1 (h x).2.2.2 (h x).1 hε hlt
  refine ⟨cw, j, hfr _ j, hj, fun z hz' ↦ (hz z hz').trans ?_⟩
  -- The cell `e x` is the cell of the chart `φ x`. By definition of `e`, the pair `e x` is
  -- `⟨ind x, (morseRelCWComplexCellEquiv … (ind x)).symm ⟨x, rfl⟩⟩` up to unfolding `Equiv.symm`,
  -- `Equiv.trans`, `Equiv.sigmaCongrRight` and `Equiv.sigmaFiberEquiv`, so `(e x).fst` reduces to
  -- `ind x` and `hE` is `Equiv.apply_symm_apply`. Rewriting `e x` to this pair is not possible,
  -- since the type `cell _ (e x).fst` of `(e x).snd` depends on `(e x).fst`.
  have hE : morseRelCWComplexCellEquiv hfc φ hdisj ind hk hε hdisc (fun x ↦ (h x).1) (ind x)
      (e x).snd = ⟨x, rfl⟩ := Equiv.apply_symm_apply _ _
  have hmap := congrFun (coe_map_morseRelCWComplex hfc φ hdisj ind hk hε hdisc (fun x ↦ (h x).1)
    (ind x) (e x).snd) z
  rw [hE] at hmap
  exact hmap.symm

end IsAdaptedPseudoGradient

end TauCeti
