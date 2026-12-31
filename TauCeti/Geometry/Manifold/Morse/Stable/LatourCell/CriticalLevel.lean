/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CoproductBasis
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AttachedDisk
public import TauCeti.Geometry.Manifold.Morse.Cell.Homology
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.Stable.CharacteristicDisc
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band

/-!
# The Latour cells of a critical level generate the relative homology across it

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, and `c₀` the only critical value of `f` in `[a, b]`, where `a < c₀ < b`. The relative
homology `Hₘ({f ≤ b}, {f ≤ a}; k)` is free on the critical points of index `m` on the level `c₀`:
the Morse lemma provides a cell for each of them, a small disc in a chart. These cells depend on
the charts. The flow of `X` provides canonical ones, the Latour cells `Ū(p)`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), the compactified unstable manifolds. A broken
half-trajectory has an end, and the half-trajectories of the boundary `∂Ū(p)` descend from a lower
critical point, so the end point map is a map of pairs `(Ū(p), ∂Ū(p)) ⟶ ({f ≤ b}, {f ≤ a})`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellEndMap`). The main result is that the images of
fundamental classes of the Latour cells of index `m` form a basis of `Hₘ({f ≤ b}, {f ≤ a}; k)`, over
any commutative ring `k`.

Thus the fundamental chains of the Latour cells, from which the comparison of the Morse complex with
the chains of `M` and of fibrations over `M` is built, induce an isomorphism from the free module on
the critical points of a level to the homology across the level.

## Outline of the proof

Take Morse charts at the critical points of the level in which `X` is linear, and a small `ε > 0`.
The part of the unstable manifold of `p` above the level `c₀ - ε` is the cell of the chart
(`TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_eq_image_morseCellMap`). So the characteristic
map `(Dᵐ, Sᵐ⁻¹) ⟶ ({f ≤ c₀ + ε}, {f ≤ c₀ - ε})` of the cell lifts to `Ū(p)`, and `Ū(p)` is this
disc attached to the closed subset of the half-trajectories ending in `{f ≤ c₀ - ε}`. A fundamental
class of `Ū(p)` generates the local homology at the centre of the disc, so modulo this subset it is
the image of a generator of `Hₘ(Dᵐ, Sᵐ⁻¹; k)`
(`TauCeti.exists_span_eq_top_and_singularHomologyMap_eq`). The characteristic maps present the
homology across the level as a coproduct
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`), so these images form a
basis. The regular collars between `c₀ ± ε` and `a`, `b` do not change the homology.

The theorem needs neither the Morse–Smale condition nor the density of the levels at which the
half-trajectories are recorded. These serve to produce the fundamental classes.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellEndMap`: the end point map of a Latour cell, as a
  map of pairs into a pair of sublevels.

## Main results

The statements are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

* `exists_span_eq_top_and_morseCharacteristicPairMap_eq`: the end point map sends a fundamental
  class of a Latour cell to the image of a generator of `Hₘ(Dᵐ, Sᵐ⁻¹; k)` under the characteristic
  map of the cell of a Morse chart.
* `eventually_isZero_homology_and_bijective_toSpanSingleton_morseLatourCell`: for small `ε > 0` the
  homology of a Latour cell relative to its part ending in `{f ≤ c₀ - ε}` is free of rank one, on
  the image of a fundamental class, in the degree of the index, and zero in the others.
* `eventually_isZero_and_bijective_toSpanSingleton_homologyMap`: if moreover the levels cutting the
  Latour cell are not critical values, for small `ε > 0` its boundary does end in `{f ≤ c₀ - ε}`.
* `exists_basis_homology_sublevelPair_eq_morseLatourCellEndMap`: the images of fundamental classes
  of the Latour cells of a critical level form a basis of the relative homology across the level.
* `IsMorseSmale.exists_basis_homology_sublevelPair_eq_morseLatourCellEndMap`: for a Morse–Smale
  pseudo-gradient, and a ring whose only unit is `1`, such fundamental classes exist.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Section 2.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3.
-/

public section

noncomputable section

open CategoryTheory Limits Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}

/-! ### The end point map -/

/-- If `c₀` is the only critical value in `[a, b]`, the boundary of the Latour cell of a critical
point on the level `c₀` ends in `{f ≤ a}`. -/
theorem forall_mem_morseLatourCellBoundary_apply_fst_le
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {a b c₀ : ℝ} (hcb : c₀ < b)
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c₀)
    (p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀})) :
    ∀ w ∈ hX.morseLatourCellBoundary c p, f w.val.1 ≤ a := by
  have hp : f p = c₀ := p.property.2
  exact fun w ↦ apply_fst_le_of_mem_morseLatourCellBoundary (x := ⟨p, p.property.1⟩) hc
    fun z hz hzp ↦ not_lt.1 fun haz ↦ (hzp.trans_eq hp).ne
      (hcrit z hz ⟨haz.le, ((hzp.trans_eq hp).trans hcb).le⟩)

variable (hX c) in
/-- **The end point map of a Latour cell, as a map of pairs.** For `f x ≤ b`, the broken
half-trajectories leaving `x` end in the sublevel `{f ≤ b}`. If those of a subset `B` of the Latour
cell end in `{f ≤ a}`, this is a map of pairs `(Ū(x), B) ⟶ ({f ≤ b}, {f ≤ a})`. -/
def morseLatourCellEndMap {x : M} {a b : ℝ} (hab : a ≤ b) (hb : f x ≤ b)
    {B : Set (hX.morseLatourCell c x)} (hB : ∀ w ∈ B, f w.val.1 ≤ a) :
    TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x)) B ⟶ sublevelPair f hab :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun w : hX.morseLatourCell c x ↦
      ⟨w.val.1, (apply_fst_morseLatourCell_le w).trans hb⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun w : B ↦ ⟨w.val.val.1, hB _ w.property⟩, by fun_prop⟩) rfl

/-- The end point map of a Latour cell sends a half-trajectory to its end. -/
@[simp]
theorem coe_morseLatourCellEndMap_fst_apply {x : M} {a b : ℝ} (hab : a ≤ b) (hb : f x ≤ b)
    {B : Set (hX.morseLatourCell c x)} (hB : ∀ w ∈ B, f w.val.1 ≤ a)
    (w : hX.morseLatourCell c x) :
    (TopPair.Hom.fst (hX.morseLatourCellEndMap c hab hb hB) w).val = w.val.1 :=
  (rfl)

/-- Enlarging the sublevels, the end point map of a Latour cell is followed by the inclusion of
pairs. -/
@[reassoc (attr := simp)]
theorem morseLatourCellEndMap_comp_sublevelPairInclusion {x : M} {a b a' b' : ℝ} (hab : a ≤ b)
    (hab' : a' ≤ b') (ha : a ≤ a') (hbb' : b ≤ b') (hb : f x ≤ b)
    {B : Set (hX.morseLatourCell c x)} (hB : ∀ w ∈ B, f w.val.1 ≤ a) :
    hX.morseLatourCellEndMap c hab hb hB ≫ sublevelPairInclusion f hab hab' ha hbb' =
      hX.morseLatourCellEndMap c hab' (hb.trans hbb') fun w hw ↦ (hB w hw).trans ha :=
  TopPair.hom_ext_of_fst _ <| by
    ext w
    refine Subtype.ext ?_
    simp only [TopPair.Hom.fst_comp, sublevelPairInclusion_fst, ConcreteCategory.comp_apply,
      TopCat.hom_ofHom, coe_morseLatourCellEndMap_fst_apply]
    exact (ContinuousMap.inclusion_apply_coe _ _).trans
      (coe_morseLatourCellEndMap_fst_apply hab hb hB w)

/-- Shrinking the subset of the Latour cell, the inclusion of pairs is followed by the end point
map. -/
@[reassoc (attr := simp)]
theorem ofSubsetMap_comp_morseLatourCellEndMap {x : M} {a b : ℝ} (hab : a ≤ b) (hb : f x ≤ b)
    {B B' : Set (hX.morseLatourCell c x)}
    (h : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x))) B B') (hB' : ∀ w ∈ B', f w.val.1 ≤ a) :
    TopPair.ofSubsetMap (𝟙 _) h ≫ hX.morseLatourCellEndMap c hab hb hB' =
      hX.morseLatourCellEndMap c hab hb fun w hw ↦ hB' w (h hw) :=
  TopPair.hom_ext_of_fst _ <| by
    ext w
    refine Subtype.ext ?_
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply,
      coe_morseLatourCellEndMap_fst_apply, coe_morseLatourCellEndMap_fst_apply,
      CategoryTheory.id_apply]

/-! ### The disc of a Latour cell above a lower level -/

section Disc

variable {x : M} (φ : MorseChart E f x)
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  {ε : ℝ} (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E),
    manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → y j = 0} ⊆ φ.normalizedChart.target)

include hφ hdisc in
/-- **The characteristic disc lifts to the Latour cell.** -/
private theorem exists_lift (hf : IsMorse 𝓘(ℝ, E) f) (hε : 0 < ε)
    (hB : ∀ w ∈ hX.morseLatourCellBoundary c x, f w.val.1 ≤ f x - ε) :
    ∃ χ : C(TopCat.disk.{u} (manifoldMorseIndex 𝓘(ℝ, E) f x), hX.morseLatourCell c x),
      Injective χ ∧ (∀ w, χ w ∉ hX.morseLatourCellBoundary c x) ∧
      (∀ w, (χ w).val.1 = φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap
        (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)) ε w.down) ∧
      {w | f w.val.1 ≤ f x - ε} ∪ range χ = univ := by
  set k := manifoldMorseIndex 𝓘(ℝ, E) f x
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph
  have hk : k ≤ Module.finrank ℝ E := manifoldMorseIndex_le_finrank
  have himage : hX.flow.unstableSet x ∩ {y | f x - ε ≤ f y} =
      ψ.morseCellMap hk ε '' closedBall 0 1 :=
    hX.unstableSet_inter_eq_image_morseCellMap φ hφ hdisc hf hε
  obtain ⟨Φ, hΦ⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) x
  have hmem (w : TopCat.disk.{u} k) : ψ.morseCellMap hk ε w.down ∈ hX.flow.unstableSet x :=
    (himage.symm.subset (mem_image_of_mem _ w.down.property)).1
  have hcont : Continuous fun w : TopCat.disk.{u} k ↦ ψ.morseCellMap hk ε w.down :=
    (ψ.continuousOn_morseCellMap hdisc hk).comp_continuous (by fun_prop) fun w ↦ w.down.property
  let χ : C(TopCat.disk.{u} k, hX.morseLatourCell c x) :=
    ⟨fun w ↦ (Φ.symm ⟨_, hmem w⟩).val, by fun_prop⟩
  have hχ (w) : (χ w).val.1 = ψ.morseCellMap hk ε w.down :=
    (hΦ (Φ.symm ⟨_, hmem w⟩)).symm.trans (congrArg Subtype.val (Φ.apply_symm_apply _))
  refine ⟨χ, fun v w hvw ↦ ?_, fun w ↦ (Φ.symm ⟨_, hmem w⟩).property, hχ,
    eq_univ_of_forall fun w ↦ or_iff_not_imp_left.2 fun hw ↦ ?_⟩
  · have h : ψ.morseCellMap hk ε v.down = ψ.morseCellMap hk ε w.down := by rw [← hχ, hvw, hχ]
    exact ULift.ext (Subtype.ext
      (ψ.injOn_morseCellMap hdisc hk hε v.down.property w.down.property h))
  · -- Above the level `f x - ε` the half-trajectory `w` is unbroken, and ends in the disc.
    have hwB : w ∉ hX.morseLatourCellBoundary c x := fun h ↦ hw (hB w h)
    have hwf : f x - ε ≤ f w.val.1 := (not_le.1 hw).le
    obtain ⟨v, hv, hvw⟩ := himage.subset
      ⟨hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hwB, hwf⟩
    refine ⟨ULift.up ⟨v, hv⟩, ?_⟩
    have h : (⟨_, hmem (ULift.up ⟨v, hv⟩)⟩ : hX.flow.unstableSet x) = Φ ⟨w, hwB⟩ :=
      Subtype.ext (hvw.trans (hΦ ⟨w, hwB⟩).symm)
    exact congrArg Subtype.val ((congrArg Φ.symm h).trans (Φ.symm_apply_apply _))

include hφ hdisc in
/-- **A Latour cell is a closed subset with a disc attached.** The characteristic disc of `x` lifts
to a map of pairs into the Latour cell, relative to its part ending in `{f ≤ f x - ε}`. It is
injective, avoids the boundary, meets this part exactly in the sphere, and covers the rest. -/
private theorem exists_lift_pairMap (hf : IsMorse 𝓘(ℝ, E) f) (hε : 0 < ε)
    (hB : ∀ w ∈ hX.morseLatourCellBoundary c x, f w.val.1 ≤ f x - ε) :
    ∃ χ : diskBoundaryPair.{u} (manifoldMorseIndex 𝓘(ℝ, E) f x) ⟶
        TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x)) {w | f w.val.1 ≤ f x - ε},
      Injective (TopPair.Hom.fst χ) ∧
      (∀ w, TopPair.Hom.fst χ w ∉ hX.morseLatourCellBoundary c x) ∧
      (∀ w, (TopPair.Hom.fst χ w : hX.morseLatourCell c x) ∈
        {w : hX.morseLatourCell c x | f w.val.1 ≤ f x - ε} →
          w ∈ range (TopCat.diskBoundaryInclusion.{u} _)) ∧
      {w | f w.val.1 ≤ f x - ε} ∪ range (TopPair.Hom.fst χ) = univ ∧
      ∀ w : TopCat.disk.{u} (manifoldMorseIndex 𝓘(ℝ, E) f x),
        (TopPair.Hom.fst χ w : hX.morseLatourCell c x).val.1 =
          φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap
            (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)) ε w.down := by
  obtain ⟨χ, hχ, hχB, hχψ, hcover⟩ := exists_lift (c := c) φ hφ hdisc hf hε hB
  -- The lifted disc meets the lower part exactly in its boundary sphere.
  have hsphere (w : TopCat.disk.{u} (manifoldMorseIndex 𝓘(ℝ, E) f x)) :
      χ w ∈ {w : hX.morseLatourCell c x | f w.val.1 ≤ f x - ε} ↔
        w ∈ range (TopCat.diskBoundaryInclusion.{u} _) := by
    rw [mem_range_diskBoundaryInclusion_iff, ← mem_sphere_zero_iff_norm,
      ← OpenPartialHomeomorph.closedBall_inter_preimage_morseCellMap_sublevel hdisc
        (φ.eq_quadratic_normalizedChart_of_eq (rfl : f x = f x) rfl)
        manifoldMorseIndex_le_finrank hε]
    refine Iff.trans ?_ (and_iff_right w.down.property).symm
    exact iff_of_eq (congrArg (f · ≤ f x - ε) (hχψ w))
  exact ⟨TopPair.ofHom (TopCat.ofHom χ) (TopCat.ofHom ⟨fun s ↦
    ⟨χ (TopCat.diskBoundaryInclusion _ s), (hsphere _).2 ⟨s, rfl⟩⟩, by fun_prop⟩) rfl,
    hχ, hχB, fun w ↦ (hsphere w).1, hcover, hχψ⟩

include hφ hdisc in
/-- **The lifted characteristic disc computes the homology of a Latour cell.** The lift of the
characteristic disc of `x` induces isomorphisms from the homology of `(Dᵐ, Sᵐ⁻¹)` to the homology of
the Latour cell relative to its part ending in `{f ≤ f x - ε}`, and through them a fundamental class
of the Latour cell relative to its boundary is the image of a generator. -/
private theorem exists_lift_pairMap_and_span_eq_top (k : Type u) [Ring k]
    (hf : IsMorse 𝓘(ℝ, E) f) (hε : 0 < ε)
    (hB : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x))) (hX.morseLatourCellBoundary c x)
      {w | f w.val.1 ≤ f x - ε}) :
    ∃ χ : diskBoundaryPair.{u} (manifoldMorseIndex 𝓘(ℝ, E) f x) ⟶
        TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x)) {w | f w.val.1 ≤ f x - ε},
      (∀ q, IsIso (TopPair.singularHomologyMap χ (ModuleCat.of k k) q)) ∧
      (∀ ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
            (manifoldMorseIndex 𝓘(ℝ, E) f x), IsFundamentalClassRel ν →
        ∃ δ : ((diskBoundaryPair.{u} (manifoldMorseIndex 𝓘(ℝ, E) f x)).singularHomology
            (ModuleCat.of k k) (manifoldMorseIndex 𝓘(ℝ, E) f x) : ModuleCat k),
          (k ∙ δ) = ⊤ ∧ (TopPair.singularHomologyMap χ (ModuleCat.of k k) _).hom δ =
            (TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hB) (ModuleCat.of k k) _).hom
              ((TopPair.singularCubicalHomologyIso k _ _).inv.hom ν)) ∧
      ∀ w : TopCat.disk.{u} (manifoldMorseIndex 𝓘(ℝ, E) f x),
        (TopPair.Hom.fst χ w : hX.morseLatourCell c x).val.1 =
          φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap
            (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)) ε w.down := by
  obtain ⟨χ, hχ, hχB, hχA, hcover, hχψ⟩ := exists_lift_pairMap (c := c) φ hφ hdisc hf hε hB
  have hA : IsClosed {w : hX.morseLatourCell c x | f w.val.1 ≤ f x - ε} := isClosed_le
    (hf.contMDiff.continuous.comp (continuous_fst.comp continuous_subtypeVal)) continuous_const
  exact ⟨χ, TopPair.isIso_singularHomologyMap_of_attach_disk (ModuleCat.of k k) hA χ hχ hχA hcover,
    fun ν hν ↦ exists_span_eq_top_and_singularHomologyMap_eq
      (X := TopCat.of (hX.morseLatourCell c x)) (B := hX.morseLatourCellBoundary c x)
      hB hA χ hχ hχA hcover ((TopPair.singularCubicalHomologyIso k _ _).inv.hom ν)
      (subset_compl_singleton_iff.2 (hχB _)) ((isFundamentalClassRel_iff ν).1 hν _ (hχB _)), hχψ⟩

omit hdisc in
include hφ in
/-- **A fundamental class of a Latour cell is a generator of its characteristic disc.** Let `X` be
linear in the Morse chart `φ` at a critical point `x` of index `m` on the level `c₀`, and let the
target of the normalized chart contain the closed disc of radius `√ε` in the plane where the
coordinates from the `m`-th on vanish. Let the broken half-trajectories of the boundary of the
Latour cell of `x` end in `{f ≤ c₀ - ε}`. Then the end point map sends a fundamental class `ν` of
the Latour cell relative to its boundary to the image in `Hₘ({f ≤ c₀ + ε}, {f ≤ c₀ - ε}; k)` of a
generator of `Hₘ(Dᵐ, Sᵐ⁻¹; k)` under the characteristic map of the cell of `φ`. -/
theorem exists_span_eq_top_and_morseCharacteristicPairMap_eq {k : Type u} [Ring k]
    (hf : IsMorse 𝓘(ℝ, E) f) (hε : 0 < ε) {c₀ : ℝ} (hx : f x = c₀) {m : ℕ}
    (hm : manifoldMorseIndex 𝓘(ℝ, E) f x = m)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), m ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.target)
    (hB : ∀ w ∈ hX.morseLatourCellBoundary c x, f w.val.1 ≤ c₀ - ε)
    {ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology m}
    (hν : IsFundamentalClassRel ν) :
    ∃ δ : ((diskBoundaryPair.{u} m).singularHomology (ModuleCat.of k k) m : ModuleCat k),
      (k ∙ δ) = ⊤ ∧
        ((diskBoundaryPair.{u} m).singularHomologyMap
          (φ.normalizedChart.toOpenPartialHomeomorph.morseCharacteristicPairMap hdisc
            (φ.eq_quadratic_normalizedChart_of_eq hx hm)
            (hm ▸ manifoldMorseIndex_le_finrank) hε.le) (ModuleCat.of k k) m).hom δ =
          (TopPair.singularHomologyMap (hX.morseLatourCellEndMap c (by linarith)
            (by linarith : f x ≤ c₀ + ε) hB) (ModuleCat.of k k) m).hom
              ((TopPair.singularCubicalHomologyIso k _ m).inv.hom ν) := by
  subst hx hm
  have hψf := φ.eq_quadratic_normalizedChart_of_eq (rfl : f x = f x) rfl
  let A : Set (hX.morseLatourCell c x) := {w | f w.val.1 ≤ f x - ε}
  have hBA : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x))) (hX.morseLatourCellBoundary c x) A :=
    hB
  obtain ⟨χA, -, hgen, hχψ⟩ := exists_lift_pairMap_and_span_eq_top (c := c) φ hφ hdisc k hf hε hBA
  obtain ⟨δ, hδ, hδν⟩ := hgen ν hν
  refine ⟨δ, hδ, ?_⟩
  -- Both maps of pairs factor through the pair of the Latour cell and `A`.
  let eA := hX.morseLatourCellEndMap c (by linarith : f x - ε ≤ f x + ε)
    (by linarith : f x ≤ f x + ε) (B := A) fun _ hw ↦ hw
  have h₁ : OpenPartialHomeomorph.morseCharacteristicPairMap hdisc hψf
      manifoldMorseIndex_le_finrank hε.le = χA ≫ eA := TopPair.hom_ext_of_fst _ <| by
    ext w
    refine Subtype.ext ((congrArg Subtype.val (ConcreteCategory.congr_hom
      (OpenPartialHomeomorph.morseCharacteristicPairMap_fst hdisc hψf _ hε.le) w)).trans ?_)
    exact (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply hdisc hψf _ hε.le w).trans
      (hχψ w).symm
  have h₂ : hX.morseLatourCellEndMap c (by linarith) (by linarith : f x ≤ f x + ε) hB =
      TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x))) hBA ≫ eA :=
    (ofSubsetMap_comp_morseLatourCellEndMap _ _ hBA _).symm
  rw [h₁, h₂, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact congrArg _ hδν

end Disc

/-- **The homology of a Latour cell relative to a lower sublevel.** Let `x` be a critical point of
index `m` on the level `c₀` of a Morse function `f` on a compact manifold. For all small `ε > 0`, if
the half-trajectories of the boundary of the Latour cell `Ū(x)` end in `{f ≤ c₀ - ε}`, then over
every commutative ring `k` the homology of `Ū(x)` relative to its part ending in `{f ≤ c₀ - ε}`
vanishes outside degree `m`, where it is free on the image of any fundamental class of `Ū(x)`
relative to its boundary. -/
theorem eventually_isZero_homology_and_bijective_toSpanSingleton_morseLatourCell
    (hf : IsMorse 𝓘(ℝ, E) f) {x : M} (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) {c₀ : ℝ} (hxc : f x = c₀)
    {m : ℕ} (hm : manifoldMorseIndex 𝓘(ℝ, E) f x = m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hB : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x)))
        (hX.morseLatourCellBoundary c x) {w | f w.val.1 ≤ c₀ - ε}) (k : Type u) [CommRing k],
      (∀ q ≠ m, IsZero (((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
        {w | f w.val.1 ≤ c₀ - ε}).cubicalChainComplex k).homology q)) ∧
      ∀ ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology m,
        IsFundamentalClassRel ν → Bijective (LinearMap.toSpanSingleton k _
          ((HomologicalComplex.homologyMap
            (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap (𝟙 _) hB)) m).hom ν)) := by
  obtain ⟨φ, hφ, -, hball⟩ := hX.exists_pairwise_disjoint_linear_morseCharts
    (finite_singleton x) (singleton_subset_iff.2 hx)
  subst hm hxc
  filter_upwards [hball, self_mem_nhdsWithin] with ε hball hε hB k _
  -- The lifted characteristic disc computes the relative homology.
  obtain ⟨χ, hiso, hgen, -⟩ := exists_lift_pairMap_and_span_eq_top (c := c) (φ ⟨x, rfl⟩)
    (hφ ⟨x, rfl⟩) (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball ⟨x, rfl⟩)) k hf
    hε hB
  let e (q : ℕ) := asIso (TopPair.singularHomologyMap χ (ModuleCat.of k k) q) ≪≫
    TopPair.singularCubicalHomologyIso k _ q
  refine ⟨fun q hq ↦ (isZero_singularHomology_diskBoundaryPair_of_ne _ hq).of_iso (e q).symm,
    fun ν hν ↦ ?_⟩
  obtain ⟨δ, hδ, hδν⟩ := hgen ν hν
  have hν' : (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
      (TopPair.ofSubsetMap (𝟙 _) hB)) (manifoldMorseIndex 𝓘(ℝ, E) f x)).hom ν =
        (e _).toLinearEquiv δ := by
    rw [TopPair.homologyMap_cubicalChainComplexMap_eq]
    simp only [e, Iso.toLinearEquiv_apply, Iso.trans_hom, asIso_hom, ModuleCat.comp_apply]
    exact congrArg _ hδν.symm
  rw [hν']
  refine LinearEquiv.bijective_toSpanSingleton_of_span_eq_top ((e _).toLinearEquiv.symm ≪≫ₗ
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of k k) _).toLinearEquiv)
      ((e _).toLinearEquiv.span_singleton_apply_eq_top_iff.2 hδ)

/-- **The homology of a Latour cell modulo its lower part.** Let `f` be a Morse function on a
compact manifold with adapted pseudo-gradient `X`, and `x` a critical point of index `m`. Let the
Latour cell `Ū(x)` be cut along levels `c` which are not critical values. For all small `ε > 0`,
the half-trajectories of the boundary `∂Ū(x)` end in `{f ≤ f x - ε}`, and the relative homology of
`Ū(x)` modulo the half-trajectories ending in `{f ≤ f x - ε}` vanishes in degrees other than `m`,
while in degree `m` it is free of rank one over every commutative ring `k`, on the image of any
fundamental class of `Ū(x)` relative to its boundary. -/
theorem eventually_isZero_and_bijective_toSpanSingleton_homologyMap (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (x : criticalPoints 𝓘(ℝ, E) f) {m : ℕ}
    (hm : manifoldMorseIndex 𝓘(ℝ, E) f x = m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hB : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x)))
        (hX.morseLatourCellBoundary c x) {w | f w.val.1 ≤ f x - ε},
      ∀ (k : Type u) [CommRing k],
        (∀ i ≠ m, IsZero (((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          {w | f w.val.1 ≤ f x - ε}).cubicalChainComplex k).homology i)) ∧
        ∀ ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
            (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology m,
          IsFundamentalClassRel ν → Bijective (LinearMap.toSpanSingleton k _
            ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
              (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x))) hB)) m).hom ν)) := by
  -- No other critical value lies within `ε` of `f x`.
  have hcont := hf.contMDiff.continuous
  filter_upwards [eventually_isZero_homology_and_bijective_toSpanSingleton_morseLatourCell
    (hX := hX) (c := c) hf x.property rfl hm,
    hcont.continuousOn.eventually_criticalPoints_inter_preimage_Icc_subset
      (c := f x) one_pos (isClosed_Icc.preimage hcont).isCompact
      ((hf.finite_criticalPoints.inter_of_left _).image f)] with ε hcell ⟨hε, _, _, hgap⟩
  have hB : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x))) (hX.morseLatourCellBoundary c x)
      {w | f w.val.1 ≤ f x - ε} := forall_mem_morseLatourCellBoundary_apply_fst_le hc
    (lt_add_of_pos_right _ hε) (fun y hy hyI ↦ hgap ⟨hy, hyI⟩) ⟨x, x.property, rfl⟩
  exact ⟨hB, fun k _ ↦ hcell hB k⟩

/-! ### The homology across a critical level -/

/-- The basis theorem for a narrow symmetric band and singular homology. -/
private theorem exists_width_and_basis_singularHomology (hX : IsAdaptedPseudoGradient f X)
    (c : ι → ℝ) (hf : IsMorse 𝓘(ℝ, E) f) {a b c₀ : ℝ} (hac : a < c₀) (hcb : c₀ < b)
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c₀) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ min (c₀ - a) (b - c₀) ∧ ∀ {k : Type u} [CommRing k] (m : ℕ)
      (hB : ∀ p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}),
        ∀ w ∈ hX.morseLatourCellBoundary c p, f w.val.1 ≤ c₀ - ε)
      (ν : ∀ p : {p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) //
        manifoldMorseIndex 𝓘(ℝ, E) f p = m},
        ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c p.val))
          (hX.morseLatourCellBoundary c p.val)).cubicalChainComplex k).homology m)
      (_ : ∀ p, IsFundamentalClassRel (ν p)),
      ∃ B : Basis {p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) //
          manifoldMorseIndex 𝓘(ℝ, E) f p = m} k
          ((sublevelPair f (by linarith : c₀ - ε ≤ c₀ + ε)).singularHomology
            (ModuleCat.of k k) m : ModuleCat k),
        ∀ p, B p = (TopPair.singularHomologyMap (hX.morseLatourCellEndMap c (by linarith)
          (by linarith [show f p.val = c₀ from p.val.property.2] : f p.val ≤ c₀ + ε)
          (hB p.val)) (ModuleCat.of k k) m).hom
            ((TopPair.singularCubicalHomologyIso k _ m).inv.hom (ν p)) := by
  have hC : (criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}).Finite :=
    hf.finite_criticalPoints.subset inter_subset_left
  have := hC.to_subtype
  obtain ⟨φ, hφ, hdisj, hball⟩ :=
    hX.exists_pairwise_disjoint_linear_morseCharts hC inter_subset_left
  obtain ⟨ε, hball, hεδ, hε⟩ := (hball.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (lt_min (sub_pos.2 hac) (sub_pos.2 hcb)))).and
      self_mem_nhdsWithin)).exists
  refine ⟨ε, hε, hεδ, fun {k} _ m hB ν hν ↦ ?_⟩
  have hband := Icc_subset_and_isCompact_preimage_Icc hf.contMDiff.continuous
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact hεδ
  have hdisj' : Pairwise (Disjoint on fun p ↦ (φ p).normalizedChart.source) := by
    simpa only [MorseChart.normalizedChart_source] using hdisj
  -- The characteristic maps of the cells of the charts exhibit the homology as a coproduct.
  have hiso := isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap hf.contMDiff
    (fun p ↦ (φ p).normalizedChart)
    hdisj'
    (fun _ ↦ manifoldMorseIndex_le_finrank) hε hball
    (fun p ↦ (φ p).eq_quadratic_normalizedChart_of_eq p.property.2 rfl) hband.2
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx.1, hcrit x hx.1 (hband.1 hx.2)⟩, by
      rw [MorseChart.normalizedChart_source]; exact MorseBottChart.mem_source _⟩)
    (ModuleCat.of k k) m
  -- Fundamental classes of the Latour cells are generators of the summands.
  choose δ hδ hδν using fun p : {p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) //
      manifoldMorseIndex 𝓘(ℝ, E) f p = m} ↦
    exists_span_eq_top_and_morseCharacteristicPairMap_eq (c := c) (φ p.val) (hφ p.val) hf hε
      p.val.property.2 p.property
      (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball p.val)) (hB p.val) (hν p)
  exact (ModuleCat.exists_basis_of_isIso_sigmaDesc
    (fun p ↦ (diskBoundaryPair.{u} m).singularHomologyMap
      ((φ p.val).normalizedChart.toOpenPartialHomeomorph.morseCharacteristicPairMap
        (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball p.val))
        ((φ p.val).eq_quadratic_normalizedChart_of_eq p.val.property.2 p.property)
        (p.property ▸ manifoldMorseIndex_le_finrank) hε.le) (ModuleCat.of k k) m)
    (fun _ ↦ (singularHomologyDiskBoundaryPairIso (ModuleCat.of k k) m).toLinearEquiv)
    hδ).imp fun _ h p ↦ (h p).trans (hδν p)

/-- **The Latour cells of a critical level generate the relative homology across it.** Let `f` be
a Morse function on a compact manifold with adapted pseudo-gradient `X`, and let `c₀` be the only
critical value of `f` in `[a, b]`, with `a < c₀ < b`. Let the Latour cells be cut along levels `c`
which are not critical values. For each critical point `p` of index `m` on the level `c₀`, let
`ν p` be a fundamental class over a commutative ring `k` of the Latour cell of `p` relative to its
boundary. Then the images of the `ν p` under the end point maps
`(Ū(p), ∂Ū(p)) ⟶ ({f ≤ b}, {f ≤ a})` form a basis of `Hₘ({f ≤ b}, {f ≤ a}; k)`. -/
theorem exists_basis_homology_sublevelPair_eq_morseLatourCellEndMap (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {a b c₀ : ℝ} (hac : a < c₀)
    (hcb : c₀ < b) (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c₀)
    {k : Type u} [CommRing k] {m : ℕ}
    {ν : ∀ p : {p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) //
      manifoldMorseIndex 𝓘(ℝ, E) f p = m},
      ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c p.val))
        (hX.morseLatourCellBoundary c p.val)).cubicalChainComplex k).homology m}
    (hν : ∀ p, IsFundamentalClassRel (ν p)) :
    ∃ B : Basis {p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) //
        manifoldMorseIndex 𝓘(ℝ, E) f p = m} k
        (((sublevelPair f (hac.trans hcb).le).cubicalChainComplex k).homology m),
      ∀ p, B p = (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
        (hX.morseLatourCellEndMap c (hac.trans hcb).le (p.val.property.2.trans_le hcb.le)
          (forall_mem_morseLatourCellBoundary_apply_fst_le hc hcb hcrit p.val))) m).hom
            (ν p) := by
  obtain ⟨ε, hε, hεδ, h⟩ := hX.exists_width_and_basis_singularHomology c hf hac hcb hcrit
  have hεa : a ≤ c₀ - ε := by linarith [hεδ.trans (min_le_left _ _)]
  have hεb : c₀ + ε ≤ b := by linarith [hεδ.trans (min_le_right _ _)]
  have hBa := forall_mem_morseLatourCellBoundary_apply_fst_le (hX := hX) hc hcb hcrit
  have hcf := hf.contMDiff.continuous
  have hK (s t : ℝ) : IsCompact (f ⁻¹' Icc s t) := (isClosed_Icc.preimage hcf).isCompact
  obtain ⟨B, hB⟩ := h m (fun p w hw ↦ (hBa p w hw).trans hεa) ν hν
  -- Narrowing the band to `[c₀ - ε, c₀ + ε]` is compatible with the end point maps.
  let e := singularHomologySublevelPairIsoOfCriticalValue hf.contMDiff (by linarith : c₀ - ε < c₀)
    (by linarith : c₀ < c₀ + ε) hac hcb (hK _ _) (hK _ _)
    (fun x hx hfx ↦ hcrit x hx ⟨hεa.trans hfx.1, hfx.2.trans hεb⟩) hcrit (ModuleCat.of k k) m
  refine ⟨B.map (e ≪≫ TopPair.singularCubicalHomologyIso k _ m).toLinearEquiv, fun p ↦ ?_⟩
  have hp : f p.val = c₀ := p.val.property.2
  have he : TopPair.singularHomologyMap (hX.morseLatourCellEndMap c (by linarith)
        (by linarith : f p.val ≤ c₀ + ε) fun w hw ↦ (hBa p.val w hw).trans hεa)
          (ModuleCat.of k k) m ≫ e.hom =
      TopPair.singularHomologyMap (hX.morseLatourCellEndMap c (hac.trans hcb).le
        (hp.trans_le hcb.le) (hBa p.val)) (ModuleCat.of k k) m := by
    -- Both end maps factor through the end map into the pair of the smaller levels.
    have hab₀ : min (c₀ - ε) a ≤ min (c₀ + ε) b := min_le_min (by linarith) (hac.trans hcb).le
    have hb₀ : f p.val ≤ min (c₀ + ε) b := hp.trans_le (le_min (by linarith) hcb.le)
    have hB₀ (w) (hw : w ∈ hX.morseLatourCellBoundary c p.val) : f w.val.1 ≤ min (c₀ - ε) a :=
      le_min ((hBa p.val w hw).trans hεa) (hBa p.val w hw)
    rw [← morseLatourCellEndMap_comp_sublevelPairInclusion hab₀ _ (min_le_left _ _)
        (min_le_left _ _) hb₀ hB₀, TopPair.singularHomologyMap_comp, Category.assoc,
      singularHomologyMap_comp_singularHomologySublevelPairIsoOfCriticalValue_hom,
      ← TopPair.singularHomologyMap_comp, morseLatourCellEndMap_comp_sublevelPairInclusion]
  rw [Basis.map_apply, hB, TopPair.homologyMap_cubicalChainComplexMap_eq, ← he]
  simp only [Iso.toLinearEquiv_apply, Iso.trans_hom, ModuleCat.comp_apply]

end IsAdaptedPseudoGradient

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}

/-- **The fundamental classes of the Latour cells of a critical level form a basis.** Let the
pseudo-gradient `X` be Morse–Smale, let the levels `c` be countably many, not critical values, and
dense between `c₀` and every lower critical value, and let `1` be the only unit of the commutative
ring `k`, such as `ZMod 2`. If `c₀` is the only critical value of `f` in `[a, b]`, with
`a < c₀ < b`, then `Hₘ({f ≤ b}, {f ≤ a}; k)` has a basis indexed by the critical points of index `m`
on the level `c₀`, whose members are the images of fundamental classes of their Latour cells. -/
theorem exists_basis_homology_sublevelPair_eq_morseLatourCellEndMap (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) [Countable ι]
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {a b c₀ : ℝ} (hac : a < c₀)
    (hcb : c₀ < b) (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c₀)
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) c₀ ⊆ closure (range c))
    (k : Type) [CommRing k] [Subsingleton kˣ] (m : ℕ) :
    ∃ B : Basis {p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) //
        manifoldMorseIndex 𝓘(ℝ, E) f p = m} k
        (((sublevelPair f (hac.trans hcb).le).cubicalChainComplex k).homology m),
      ∀ p : {p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) // manifoldMorseIndex 𝓘(ℝ, E) f p = m},
        ∃ ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c p.val))
            (hX.morseLatourCellBoundary c p.val)).cubicalChainComplex k).homology m,
          IsFundamentalClassRel ν ∧
            B p = (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
              (hX.morseLatourCellEndMap c (hac.trans hcb).le (p.val.property.2.trans_le hcb.le)
              (forall_mem_morseLatourCellBoundary_apply_fst_le hc hcb hcrit p.val))) m).hom ν := by
  have hex (p : {p : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) //
      manifoldMorseIndex 𝓘(ℝ, E) f p = m}) :
      ∃ ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c p.val))
        (hX.morseLatourCellBoundary c p.val)).cubicalChainComplex k).homology m,
        IsFundamentalClassRel ν := by
    obtain ⟨⟨p, hp, rfl⟩, rfl⟩ := p
    obtain ⟨ν, hν, -⟩ :=
      h.existsUnique_isFundamentalClassRel_morseLatourCell hf hc k (x := ⟨p, hp⟩) hdense
    generalize hn : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ).toNat = n at ν
    obtain rfl : manifoldMorseIndex 𝓘(ℝ, E) f p = n := (Int.toNat_natCast _).symm.trans hn
    exact ⟨ν, hν⟩
  choose ν hν using hex
  obtain ⟨B, hB⟩ :=
    IsAdaptedPseudoGradient.exists_basis_homology_sublevelPair_eq_morseLatourCellEndMap hf hc hac
      hcb hcrit hν
  exact ⟨B, fun p ↦ ⟨ν p, hν p, hB p⟩⟩

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti
