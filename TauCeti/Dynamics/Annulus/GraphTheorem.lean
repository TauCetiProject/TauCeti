/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.Sides
public import TauCeti.Dynamics.NonwanderingSet
public import TauCeti.Dynamics.TwistMap.OpenStrip.InvariantGraph
public import TauCeti.Dynamics.TwistMap.TwistLift
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Dynamics.Annulus.InvariantRegion.BirkhoffFathi
import TauCeti.Topology.Homeomorph.IsEmbedding
import TauCeti.Topology.Instances.AddCircle.BoundaryCircle
import TauCeti.Topology.Order.CylinderInclusion
import TauCeti.Topology.Order.OrderEmbedding

/-!
# Birkhoff's graph theorem

Let `H` be a homeomorphism of the closed annulus `AddCircle ℓ × [a, b]`, where `ℓ ≠ 0`, with a
positive or negative twist lift `F` (`TauCeti.IsTwistLift ℓ F` or `TauCeti.IsTwistLift ℓ F.symm`),
and suppose that every point of the open annulus is non-wandering for `H`, as is the case when `H`
preserves a finite measure of full support. Birkhoff's theorem says that every rotational invariant
curve `C` of `H` in the open annulus (`TauCeti.IsRotationalInvariantCurve`) is the graph
`{y = ψ(x)}` of a continuous function `ψ : AddCircle ℓ → (a, b)`
(`TauCeti.IsRotationalInvariantCurve.exists_continuousMap_Ioo_eq_graph`).

The theorem is first proved in an annulus with a single boundary circle
(`TauCeti.IsRotationalInvariantCurve.exists_continuousMap_eq_graph`). There the lower side of `C`,
with the boundary circle, is a relatively compact half-open annulus with frontier `C`, and `H`
preserves it, so the theorem of Birkhoff and Fathi on invariant regions
(`TauCeti.exists_continuousMap_frontier_eq_graph`) applies to it. In the closed annulus, `H`
preserves the upper boundary circle, so it restricts to the half-open annulus
`AddCircle ℓ × [a, b)`; the boundary points are non-wandering because the non-wandering set is
closed.

If moreover `F` restricts to a monotone twist map `F₀` of the open strip `ℝ × (a, b)`
(`TauCeti.IsMonotoneTwistMap`), then `ψ` is Lipschitz
(`TauCeti.IsRotationalInvariantCurve.exists_lipschitzWith_eq_graph`). Every bound for the absolute
values of the slopes `∂_yF₂ / ∂_yF₁` and `∂_y(F⁻¹)₂ / ∂_y(F⁻¹)₁` of the images of the verticals
(`TauCeti.verticalImageSlope`) at the points of `C` is a Lipschitz constant
(`TauCeti.IsMonotoneTwistMap.lipschitzWith_of_eq_graph`). This is the theorem on invariant graphs in
the strip (`TauCeti.IsOpenStripInvariantGraph.lipschitzWith_of_abs_le`), read on the annulus through
`TauCeti.IsOpenStripInvariantGraph.of_eq_graph`.

As in `TauCeti.Dynamics.Annulus.Sides`, the annulus with one boundary circle is `AddCircle ℓ × Y`
for a linear order `Y` with a least and no greatest element and an order embedding `j : Y ↪o ℝ`
with order-connected range, so that `Y` is a half-open interval `[a, b)` or `[a, ∞)`.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103-104, 1983, Chapitre I, 2.2 and 5.2, and Appendice au Chapitre I (A. Fathi),
  Théorème de Birkhoff.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Chapter 13.
-/

public section

open Function Set Filter Topology
open scoped NNReal

namespace TauCeti

/-! ### The annulus with one boundary circle -/

section HalfOpen

variable {Y : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y] [OrderBot Y]
  [NoMaxOrder Y] {j : Y ↪o ℝ} {ℓ : ℝ}

/-- **Birkhoff's graph theorem** in an annulus `AddCircle ℓ × Y` with a single boundary circle,
where `ℓ ≠ 0` and `Y` is an interval with a least and no greatest element. Let `H` be a
homeomorphism with a lift `F`, a homeomorphism of the strip `ℝ × Y` commuting with the deck
translation, whose first coordinate is strictly increasing on every vertical, or strictly decreasing
on every vertical. Let `C` be a rotational invariant curve of `H` that does not meet the boundary
circle, and suppose that the points of its lower side are non-wandering. Then `C` is the graph of a
continuous function, and its lower side is the region below the graph. -/
theorem IsRotationalInvariantCurve.exists_continuousMap_eq_graph
    (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    {F : ℝ × Y ≃ₜ ℝ × Y} {H : AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y} {C : Set (AddCircle ℓ × Y)}
    (hC : IsRotationalInvariantCurve H C) (hCbot : ∀ z ∈ C, ⊥ < z.2)
    (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hHF : ∀ (x : ℝ) (y : Y), H ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2))
    (hF : (∀ x, StrictMono fun y ↦ (F (x, y)).1) ∨ ∀ x, StrictAnti fun y ↦ (F (x, y)).1)
    (hnw : lowerSide C ⊆ nonwanderingSet H) :
    ∃ ψ : C(AddCircle ℓ, Y), (∀ θ, ⊥ < ψ θ) ∧ lowerSide C = {z | z.2 < ψ z.1} ∧
      C = {z | z.2 = ψ z.1} := by
  have hlow : ∀ z ∈ C, ¬ IsMin z.2 := fun z hz ↦ (hCbot z hz).not_isMin
  have hup : ∀ z ∈ C, ¬ IsMax z.2 := fun z _ ↦ not_isMax _
  have hside := hC.isSidePair_lowerSide_upperSide hℓ hj hlow hup
  obtain ⟨e⟩ := hC.nonempty_homeomorph_lowerSide_addCircle_prod_Ico hℓ hj hlow hup
  -- The lower side is bounded above, so its closure is compact.
  have hcpt : IsCompact (closure (lowerSide C)) := by
    have := j.compactIccSpace_of_ordConnected hj
    have : CompactSpace (AddCircle ℓ) := (AddCircle.homeomorphCircle hℓ).symm.compactSpace
    obtain ⟨b, hb⟩ := (hC.isCompact.image continuous_snd).bddAbove
    refine (isCompact_univ.prod (isCompact_Icc (a := (⊥ : Y)) (b := b))).of_isClosed_subset
      isClosed_closure (closure_minimal (fun z hz ↦ ⟨mem_univ _, bot_le, le_of_not_gt fun h ↦ ?_⟩)
        (isClosed_univ.prod isClosed_Icc))
    exact disjoint_left.1 hside.disjoint hz (mem_upperSide_of_forall_lt fun c hc ↦
      (hb (mem_image_of_mem _ hc)).trans_lt h)
  -- By invariance of domain `H` preserves the boundary circle, hence the lower side.
  have hinv : H '' lowerSide C = lowerSide C := hC.image_lowerSide_eq hℓ hj hlow hup <| by
    rw [OrderBot.atBot_eq, comap_pure, tendsto_pure, eventually_principal]
    rintro ⟨θ, y⟩ rfl
    exact snd_apply_bot_of_isOpenEmbedding hj hj hℓ H.isOpenEmbedding θ
  obtain ⟨ψ, hψ, hU, hfr⟩ := exists_continuousMap_frontier_eq_graph hj hℓ hd hHF hF
    hside.isOpen_left hcpt e hinv hnw
  exact ⟨ψ, hψ, hU, hside.frontier_left ▸ hfr⟩

end HalfOpen

section Closed

/-! ### Restriction of the closed annulus to the half-open one -/

variable {ℓ a b : ℝ} {F : ℝ × Icc a b ≃ₜ ℝ × Icc a b}
  {H : AddCircle ℓ × Icc a b ≃ₜ AddCircle ℓ × Icc a b} {C : Set (AddCircle ℓ × Icc a b)}

/-- Let `ℓ ≠ 0`, and let `F` be a positive or a negative twist lift of the strip `ℝ × [a, b]`. Then
`F` commutes with the deck translation, a point lies on the line `y = b` exactly when its image
does, and the first coordinate of `F` is strictly increasing on every vertical or strictly
decreasing on every vertical. -/
private theorem twist_data (hℓ : ℓ ≠ 0) (hF : IsTwistLift ℓ F ∨ IsTwistLift ℓ F.symm) :
    (∀ p : ℝ × Icc a b, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2)) ∧
      (∀ p : ℝ × Icc a b, ((F p).2 : ℝ) = b ↔ (p.2 : ℝ) = b) ∧
      ((∀ x, StrictMono fun y ↦ (F (x, y)).1) ∨ ∀ x, StrictAnti fun y ↦ (F (x, y)).1) := by
  rcases hF with hF | hF
  · obtain ⟨-, -, hr, -⟩ := (isTwistLift_symm_iff (F := F.symm) hℓ).1 (by rwa [F.symm_symm])
    exact ⟨hF.apply_add_period, fun p ↦ ⟨fun h ↦ by simpa using hr (F p) h,
      hF.snd_apply_of_eq_right p⟩, .inl hF.strictMono_fst_apply⟩
  · obtain ⟨hd, -, hr, hanti⟩ := (isTwistLift_symm_iff hℓ).1 hF
    exact ⟨hd, fun p ↦ ⟨fun h ↦ by simpa using hF.snd_apply_of_eq_right (F p) h, hr p⟩,
      .inr hanti⟩

/-- A lift `F` of `H` that preserves the upper boundary line restricts to the strip `ℝ × [a, b)`,
where it is a lift `G` of the restriction `K` of `H` to the annulus `AddCircle ℓ × [a, b)`. -/
private theorem exists_restriction
    (hd : ∀ p : ℝ × Icc a b, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (htop : ∀ p : ℝ × Icc a b, ((F p).2 : ℝ) = b ↔ (p.2 : ℝ) = b)
    (hHF : ∀ (x : ℝ) (y : Icc a b), H ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2)) :
    ∃ (G : ℝ × Ico a b ≃ₜ ℝ × Ico a b) (K : AddCircle ℓ × Ico a b ≃ₜ AddCircle ℓ × Ico a b),
      Semiconj cylinderInclusionIco G F ∧ Semiconj cylinderInclusionIco K H ∧
      (∀ p : ℝ × Ico a b, G (p.1 + ℓ, p.2) = ((G p).1 + ℓ, (G p).2)) ∧
      ∀ (x : ℝ) (y : Ico a b), K ((x : AddCircle ℓ), y) =
        (((G (x, y)).1 : AddCircle ℓ), (G (x, y)).2) := by
  have hi : IsEmbedding (cylinderInclusionIco : ℝ × Ico a b → ℝ × Icc a b) :=
    isOpenEmbedding_cylinderInclusionIco.isEmbedding
  obtain ⟨G, hG⟩ := hi.exists_homeomorph_semiconj F fun p ↦ by
    simp only [range_cylinderInclusionIco, mem_ofPred_eq, ne_eq, htop]
  have hdG (p : ℝ × Ico a b) : G (p.1 + ℓ, p.2) = ((G p).1 + ℓ, (G p).2) := hi.injective <| by
    have hp := hG.eq p
    simp only [cylinderInclusionIco_apply] at hp
    simp only [hG.eq, cylinderInclusionIco_apply, hd (p.1, inclusion Ico_subset_Icc_self p.2), ← hp]
  refine ⟨G, G.annulusHomeomorphOfLift hdG, hG, ?_, hdG, G.annulusHomeomorphOfLift_coe hdG⟩
  rintro ⟨θ, y⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp only [cylinderInclusionIco_apply]
  refine prodMap_apply_coe_eq_of_lift (G.annulusHomeomorphOfLift_coe hdG x y) (hHF x _) ?_
  simpa only [cylinderInclusionIco_apply, Prod.map_def, id_eq] using hG (x, y)

/-! ### The closed annulus -/

/-- **Birkhoff's graph theorem.** Let `H` be a homeomorphism of the closed annulus
`AddCircle ℓ × [a, b]`, where `ℓ ≠ 0`, with a lift `F` that is a positive twist lift, or a negative
one, that is, one whose inverse is a positive twist lift (`TauCeti.isTwistLift_symm_iff`). Suppose
that every point of the open annulus is non-wandering for `H`. Then every rotational invariant curve
of `H` in the open annulus is the graph of a continuous function `ψ : AddCircle ℓ → (a, b)`
(Herman, Appendice au Chapitre I). -/
theorem IsRotationalInvariantCurve.exists_continuousMap_Ioo_eq_graph
    (hC : IsRotationalInvariantCurve H C) (hCo : ∀ z ∈ C, (z.2 : ℝ) ∈ Ioo a b) (hℓ : ℓ ≠ 0)
    (hF : IsTwistLift ℓ F ∨ IsTwistLift ℓ F.symm)
    (hHF : ∀ (x : ℝ) (y : Icc a b), H ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2))
    (hnw : ∀ z : AddCircle ℓ × Icc a b, (z.2 : ℝ) ∈ Ioo a b → z ∈ nonwanderingSet H) :
    ∃ ψ : C(AddCircle ℓ, Ioo a b), C = {z | (z.2 : ℝ) = ψ z.1} := by
  have hab : a < b := let ⟨z, hz⟩ := hC.nonempty; (hCo z hz).1.trans (hCo z hz).2
  have : Fact (a < b) := ⟨hab⟩
  obtain ⟨hd, htop, hmono⟩ := twist_data hℓ hF
  obtain ⟨G, K, hG, hK, hdG, hKG⟩ := exists_restriction hd htop hHF
  have hG₁ (x : ℝ) (y : Ico a b) :
      (G (x, y)).1 = (F (x, inclusion Ico_subset_Icc_self y)).1 := by
    simpa only [cylinderInclusionIco_apply] using congrArg Prod.fst (hG (x, y))
  have hincl {y y' : Ico a b} (hy : y < y') :
      inclusion Ico_subset_Icc_self y < inclusion Ico_subset_Icc_self y' := hy
  have hi : IsOpenEmbedding (cylinderInclusionIco : AddCircle ℓ × Ico a b → _ × Icc a b) :=
    isOpenEmbedding_cylinderInclusionIco
  have hmem {z : AddCircle ℓ × Icc a b} (hz : (z.2 : ℝ) < b) : z ∈ range cylinderInclusionIco :=
    range_cylinderInclusionIco.superset hz.ne
  -- The open annulus is dense, so every point is non-wandering for `H`, and so for `K`.
  have hnwK : nonwanderingSet K = univ := by
    rw [← hK.preimage_nonwanderingSet hi,
      (denseRange_cylinderInclusion hab.ne).nonwanderingSet_eq_univ
        (range_cylinderInclusion.subset.trans hnw), preimage_univ]
  have himg : cylinderInclusionIco '' (cylinderInclusionIco ⁻¹' C) = C :=
    image_preimage_eq_of_subset fun z hz ↦ hmem (hCo z hz).2
  have hCK : IsRotationalInvariantCurve K (cylinderInclusionIco ⁻¹' C) :=
    .of_image hi.isEmbedding (fun z _ ↦ hK z) (himg.symm ▸ hC)
  obtain ⟨ψ, hψ, -, hCψ⟩ := hCK.exists_continuousMap_eq_graph (j := OrderEmbedding.subtype _)
    (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact ordConnected_Ico) hℓ
    (fun z hz ↦ Subtype.coe_lt_coe.1 (by simpa using (hCo _ hz).1)) hdG hKG
    (hmono.imp (fun h x _ _ hy ↦ by simpa only [hG₁] using h x (hincl hy))
      fun h x _ _ hy ↦ by simpa only [hG₁] using h x (hincl hy))
    (hnwK ▸ subset_univ _)
  refine ⟨⟨fun θ ↦ ⟨ψ θ, Subtype.coe_lt_coe.2 (hψ θ), (ψ θ).property.2⟩, by fun_prop⟩, ?_⟩
  refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨w, rfl⟩ := hmem (hCo z hz).2
    simpa using congrArg Subtype.val (hCψ.subset hz)
  · obtain ⟨w, rfl⟩ := hmem (lt_of_eq_of_lt hz (ψ z.1).property.2)
    exact hCψ.superset (Subtype.ext (by simpa using hz))

end Closed

/-! ### The Lipschitz refinement -/

section Lipschitz

variable {ℓ a b : ℝ} {f : AddCircle ℓ × Icc a b → AddCircle ℓ × Icc a b}
  {F : ℝ × Icc a b → ℝ × Icc a b} {F₀ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
  {C : Set (AddCircle ℓ × Icc a b)} {ψ : C(AddCircle ℓ, Ioo a b)}

/-- The graph of `ψ` contains the points `(x, ψ x)`. -/
private theorem mk_mem_of_eq_graph (hCψ : C = {z | (z.2 : ℝ) = ψ z.1}) (x : ℝ) :
    ((x : AddCircle ℓ), inclusion Ioo_subset_Icc_self (ψ x)) ∈ C :=
  hCψ.symm.subset rfl

/-- Let `f` be a self-map of the closed annulus with a lift `F` that agrees with `F₀` on the open
strip `ℝ × (a, b)`. If `f` maps the graph of `ψ : AddCircle ℓ → (a, b)` into itself, then the lift
of `ψ` to `ℝ` is an invariant graph of `F₀`. -/
theorem IsOpenStripInvariantGraph.of_eq_graph {F₀ : ℝ × ℝ → ℝ × ℝ} (hf : MapsTo f C C)
    (hCψ : C = {z | (z.2 : ℝ) = ψ z.1})
    (hfF : ∀ (x : ℝ) (y : Icc a b), f ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2))
    (hF₀ : ∀ (x : ℝ) (y : Icc a b), (y : ℝ) ∈ Ioo a b →
      ((F (x, y)).1, ((F (x, y)).2 : ℝ)) = F₀ (x, y)) :
    IsOpenStripInvariantGraph ℓ (Ioo a b) F₀ fun x ↦ ψ x where
  continuous := by fun_prop
  periodic x := by simp
  mem x := (ψ x).property
  snd_apply x := by
    have hz := hf (mk_mem_of_eq_graph hCψ x)
    rw [hfF, hCψ] at hz
    exact hF₀ x (inclusion Ioo_subset_Icc_self (ψ x)) (ψ x).property ▸ hz

/-- **The Lipschitz constant of an invariant graph.** Let `f` be a self-map of the closed annulus
with a lift `F` that agrees on the open strip `ℝ × (a, b)` with a monotone twist map `F₀`, and
suppose that `f` maps the graph `C` of `ψ : AddCircle ℓ → (a, b)` into itself. Then `ψ` is
`K`-Lipschitz for every bound `K` of the absolute values of the slopes `∂_yF₂ / ∂_yF₁` and
`∂_y(F⁻¹)₂ / ∂_y(F⁻¹)₁` at the points of `C` (Herman, Chapitre I, 2.2). -/
theorem IsMonotoneTwistMap.lipschitzWith_of_eq_graph
    (hF₀t : IsMonotoneTwistMap ℓ (Ioo a b) F₀) (hf : MapsTo f C C)
    (hCψ : C = {z | (z.2 : ℝ) = ψ z.1})
    (hfF : ∀ (x : ℝ) (y : Icc a b), f ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2))
    (hF₀ : ∀ (x : ℝ) (y : Icc a b), (y : ℝ) ∈ Ioo a b →
      ((F (x, y)).1, ((F (x, y)).2 : ℝ)) = F₀ (x, y)) {K : ℝ≥0}
    (hK : ∀ (x : ℝ) (y : Icc a b), ((x : AddCircle ℓ), y) ∈ C →
      |verticalImageSlope F₀ (x, y)| ≤ K)
    (hK' : ∀ (x : ℝ) (y : Icc a b), ((x : AddCircle ℓ), y) ∈ C →
      |verticalImageSlope F₀.symm (x, y)| ≤ K) : LipschitzWith K ψ :=
  AddCircle.lipschitzWith_comp_coe_iff.1 <| isometry_subtypeVal.lipschitzWith_iff K |>.1 <|
    (IsOpenStripInvariantGraph.of_eq_graph hf hCψ hfF hF₀).lipschitzWith_of_abs_le hF₀t
      (fun x ↦ hK x _ (mk_mem_of_eq_graph hCψ x)) fun x ↦ hK' x _ (mk_mem_of_eq_graph hCψ x)

/-- **Birkhoff's graph theorem, Lipschitz form.** Let `H` be a homeomorphism of the closed annulus
`AddCircle ℓ × [a, b]` with a positive twist lift `F` that agrees on the open strip `ℝ × (a, b)`
with a monotone twist map `F₀`, and suppose that every point of the open annulus is non-wandering
for `H`. Then every rotational invariant curve of `H` in the open annulus is the graph of a
Lipschitz function `ψ : AddCircle ℓ → (a, b)` (Herman, Chapitre I, 5.2). For the constant see
`TauCeti.IsMonotoneTwistMap.lipschitzWith_of_eq_graph`. -/
theorem IsRotationalInvariantCurve.exists_lipschitzWith_eq_graph
    {F : ℝ × Icc a b ≃ₜ ℝ × Icc a b} {H : AddCircle ℓ × Icc a b ≃ₜ AddCircle ℓ × Icc a b}
    (hC : IsRotationalInvariantCurve H C) (hCo : ∀ z ∈ C, (z.2 : ℝ) ∈ Ioo a b)
    (hF : IsTwistLift ℓ F) (hF₀t : IsMonotoneTwistMap ℓ (Ioo a b) F₀)
    (hHF : ∀ (x : ℝ) (y : Icc a b), H ((x : AddCircle ℓ), y) =
      (((F (x, y)).1 : AddCircle ℓ), (F (x, y)).2))
    (hF₀ : ∀ (x : ℝ) (y : Icc a b), (y : ℝ) ∈ Ioo a b →
      ((F (x, y)).1, ((F (x, y)).2 : ℝ)) = F₀ (x, y))
    (hnw : ∀ z : AddCircle ℓ × Icc a b, (z.2 : ℝ) ∈ Ioo a b → z ∈ nonwanderingSet H) :
    ∃ (K : ℝ≥0) (ψ : AddCircle ℓ → Ioo a b), LipschitzWith K ψ ∧
      C = {z | (z.2 : ℝ) = ψ z.1} := by
  obtain ⟨ψ, hCψ⟩ := hC.exists_continuousMap_Ioo_eq_graph hCo hF₀t.period_pos.ne' (.inl hF) hHF hnw
  obtain ⟨K, hK⟩ := (IsOpenStripInvariantGraph.of_eq_graph
    (mapsTo_iff_image_subset.2 hC.image_eq.subset) hCψ hHF hF₀).exists_lipschitzWith hF₀t
  exact ⟨K, ψ, AddCircle.lipschitzWith_comp_coe_iff.1
    ((isometry_subtypeVal.lipschitzWith_iff K).1 hK), hCψ⟩

end Lipschitz

end TauCeti
