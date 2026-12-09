/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.AttachedToBase
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MorseInequalities
public import TauCeti.Geometry.Manifold.Morse.Deformation.Homology
public import TauCeti.Geometry.Manifold.Morse.RelCWComplex
public import TauCeti.Analysis.Real.Sqrt

/-!
# Relative homology across a critical level of a Morse function

Let `f` be a Morse function and `c` a value with a compact band `f⁻¹[c - δ, c + δ]`. Milnor's
cell attachment theorem in CW form (`TauCeti.IsMorse.exists_relCWComplex_sublevel_deformation`)
gives a small `ε > 0` and a finite relative CW complex `C` over the lower sublevel
`M_{c-ε} = {f ≤ c - ε}`, with one `m`-cell for each critical point of index `m` on the level `c`,
onto which the upper sublevel `M_{c+ε}` strong deformation retracts. Since the deformation fixes
`C ⊇ M_{c-ε}`, the relative singular homology of the sublevel pair
`TauCeti.sublevelPair f : (M_{c+ε}, M_{c-ε})` is the relative homology of the CW pair
`(C, M_{c-ε})`, by the map induced by the inclusion of pairs
(`TauCeti.IsMorse.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair`).

Every cell of `C` is attached directly along `M_{c-ε}`, so all cellular differentials of `C`
vanish, and the relative homology is free on the critical points
(`TauCeti.IsMorse.exists_singularHomology_sublevelPair_iso_sigma`): `Hₙ(M_{c+ε}, M_{c-ε}; R)` is
the coproduct of one copy of `R` for each critical point of index `n` on the level `c`, for
coefficients in any abelian category with coproducts. Over a division ring, it has dimension the
number of these critical points times the dimension of the coefficients
(`TauCeti.IsMorse.exists_finrank_singularHomology_sublevelPair_eq`). This is the ordinary Morse
case of the identification of the relative homology across a critical level with the homology of
the critical set shifted by the index. In particular, if every critical point on the level has
index at most `d`, the relative homology of the sublevel pair is concentrated in degrees at most
`d` (`TauCeti.IsMorse.exists_isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le`).

The width `ε` can be removed: if `a < c < b`, the band `f⁻¹[a, b]` is compact and `c` is its only
critical value, then the collars `f⁻¹[a, c - ε]` and `f⁻¹[c + ε, b]` carry no relative homology,
and the long exact sequences of triples identify `Hₙ(M_b, M_a)` with `Hₙ(M_{c+ε}, M_{c-ε})`
(`TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma` and
`TauCeti.IsMorse.finrank_singularHomology_sublevelPair_eq`). These are the groups
`Hₙ(M_{aⱼ₊₁}, M_{aⱼ})` of a filtration of `M` by sublevels at values `aⱼ` separating the critical
values.

The free generators are the cells themselves. For disjoint charts `ψ i` in which
`f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`, whose sources contain the critical points of a compact
band `f⁻¹[c - ε, c + ε]`, the characteristic maps `w ↦ ψ i⁻¹(√ε • (w, 0))` of the cells, as maps
of pairs `(Dᵐ, ∂Dᵐ) ⟶ (M_{c+ε}, M_{c-ε})` (`OpenPartialHomeomorph.morseCharacteristicPairMap`),
induce an isomorphism `∐_{k i = m} Hₘ(Dᵐ, ∂Dᵐ; R) ≅ Hₘ(M_{c+ε}, M_{c-ε}; R)` in every degree `m`
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`). So the summand of a
critical point is the image of the fundamental class of its disc pair under the characteristic map
of its own chart, not merely some copy of the coefficients. For a Morse function the normalized
Morse charts at the critical points on the level provide such charts, for every small width
(`TauCeti.IsMorse.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`).

## Main results

* `TauCeti.IsMorse.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair`: across a
  critical level, the inclusion of a finite CW pair with one cell for each critical point, of
  dimension its index, induces isomorphisms on relative homology with the sublevel pair.
* `TauCeti.IsMorse.exists_singularHomology_sublevelPair_iso_sigma` and
  `TauCeti.IsMorse.exists_finrank_singularHomology_sublevelPair_eq`: the relative homology across
  a critical level is free on the critical points of the level, graded by their index.
* `TauCeti.IsMorse.exists_isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le`:
  vanishing above a bound on the indices of the critical points on the level.
* `TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma` and
  `TauCeti.IsMorse.finrank_singularHomology_sublevelPair_eq`: the same for a compact band with a
  single critical value.
* `TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap` and
  `TauCeti.IsMorse.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`: the
  characteristic maps of the cells induce an isomorphism from the coproduct of the relative
  homologies of their disc pairs onto the relative homology across the level.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Section 5.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Theorem 2.35.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {c δ : ℝ}

/-- **The relative homology across a critical level is cellular.** Let `f` be a Morse function and
`c` a value with a compact band `f⁻¹[c - δ, c + δ]`. For some `0 < ε ≤ δ` there is a finite
relative CW complex `C` over `{f ≤ c - ε}`, whose `m`-cells correspond to the critical points of
index `m` on the level `c`, such that for every coefficient object the inclusion of pairs
`(C, {f ≤ c - ε}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` induces isomorphisms on relative singular
homology. -/
theorem IsMorse.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair
    (hf : IsMorse I f) (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧ ∃ (C : Set M) (_ : RelCWComplex C {x | f x ≤ c - ε})
      (_ : RelCWComplex.Finite C) (hC : C ⊆ {x | f x ≤ c + ε}),
      (∀ m, Nonempty (cell C m ≃
        {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = m})) ∧
      ∀ {A : Type v} [Category.{w} A] [HasCoproducts.{u} A] [Preadditive A]
        [CategoryWithHomology A] (R : A) (n : ℕ),
        IsIso ((TopPair.ofInclusion (X := TopCat.of M) (base_subset_complex (C := C))
          ).singularHomologyMap (TopPair.ofInclusionMap (Y := TopCat.of M) _
            (sublevel_mono f (a := c - ε) (b := c + ε) (by linarith))
            (ContinuousMap.inclusion hC) fun _ hx ↦ hx) R n) := by
  obtain ⟨ε, hε, hεδ, C, _, _, hC, hcell, -, r, -, ⟨G⟩⟩ :=
    hf.exists_relCWComplex_sublevel_deformation hδ hcompact
  exact ⟨ε, hε, hεδ, C, inferInstance, inferInstance, hC, fun m ↦ ⟨(hcell m).choose⟩, fun R n ↦
    TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel
      (X := TopCat.of M) base_subset_complex hC r G R n⟩

/-- **The relative homology across a critical level is free on the critical points.** Let `f` be
a Morse function and `c` a value with a compact band `f⁻¹[c - δ, c + δ]`. For some `0 < ε ≤ δ`,
the relative singular homology `Hₙ({f ≤ c + ε}, {f ≤ c - ε}; R)`, with coefficients in an object
`R` of an abelian category with coproducts, is the coproduct of one copy of `R` for each critical
point of index `n` on the level `c`. In particular it vanishes when no critical point of the level
has index `n`. -/
theorem IsMorse.exists_singularHomology_sublevelPair_iso_sigma
    (hf : IsMorse I f) (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧
      ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ),
        Nonempty ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology R n ≅
          ∐ fun _ : {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = n} ↦
            R) := by
  obtain ⟨ε, hε, hεδ, C, _, _, hC, hcell, hfront, r, -, ⟨G⟩⟩ :=
    hf.exists_relCWComplex_sublevel_deformation hδ hcompact
  refine ⟨ε, hε, hεδ, fun {A} _ _ _ R n ↦ ?_⟩
  have : ∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A := fun m ↦
    have : _root_.Finite (cell C m) := FiniteType.finite_cell m
    @hasExactColimitsOfShape_discrete_finite A _ _ Abelian.hasFiniteBiproducts _ _
  -- The CW pair `(C, {f ≤ c - ε})` has the relative homology of the sublevel pair, and its cells
  -- are attached along the base, so its relative homology is free on its cells.
  have h := nonempty_singularHomology_complexBasePair_iso_sigma C R hfront n
  rw [complexBasePair_eq_ofInclusion] at h
  obtain ⟨e⟩ := h
  have hiso := TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel
    (X := TopCat.of M) base_subset_complex hC r G R n
  exact ⟨(@asIso _ _ _ _ _ hiso).symm ≪≫ e ≪≫
    Sigma.whiskerEquiv (hcell n).choose fun _ ↦ Iso.refl R⟩

/-- **The Morse numbers of a critical level.** Let `f` be a Morse function and `c` a value with a
compact band `f⁻¹[c - δ, c + δ]`. For some `0 < ε ≤ δ`, the relative singular homology
`Hₙ({f ≤ c + ε}, {f ≤ c - ε}; V)`, with coefficients in a finite-dimensional module `V` over a
division ring, is finite-dimensional, of dimension `dim V` times the number of critical points of
index `n` on the level `c`. -/
theorem IsMorse.exists_finrank_singularHomology_sublevelPair_eq
    (hf : IsMorse I f) (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧
      ∀ (k : Type u) [DivisionRing k] (V : ModuleCat.{u} k) [Module.Finite k V] (n : ℕ),
        Module.Finite k
            ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology V n :
              ModuleCat k) ∧
          finrank k
              ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology V n :
                ModuleCat k) =
            Nat.card {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = n} *
              finrank k V := by
  obtain ⟨ε, hε, hεδ, C, _, _, hC, hcell, hfront, r, -, ⟨G⟩⟩ :=
    hf.exists_relCWComplex_sublevel_deformation hδ hcompact
  refine ⟨ε, hε, hεδ, fun k _ V _ n ↦ ?_⟩
  have : _root_.Finite (cell C n) := FiniteType.finite_cell n
  have hfin := finite_singularHomology_complexBasePair C V n
  have h := finrank_singularHomology_complexBasePair_of_cellFrontier_subset C V hfront n
  rw [complexBasePair_eq_ofInclusion] at hfin h
  have hiso := TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel
    (X := TopCat.of M) base_subset_complex hC r G V n
  refine ⟨Module.Finite.equiv (@asIso _ _ _ _ _ hiso).toLinearEquiv, ?_⟩
  rw [← (@asIso _ _ _ _ _ hiso).toLinearEquiv.finrank_eq, ← Nat.card_congr (hcell n).choose]
  exact h

/-- **Vanishing above the indices across a critical level.** Let `f` be a Morse function whose
critical points on the level `c` all have index at most `d`, and let the band `f⁻¹[c - δ, c + δ]`
be compact. For some `0 < ε ≤ δ`, the relative singular homology `Hₙ({f ≤ c + ε}, {f ≤ c - ε}; R)`
vanishes for every `n > d` and every coefficient object `R` of an abelian category with
coproducts. -/
theorem IsMorse.exists_isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le
    (hf : IsMorse I f) {d : ℕ}
    (hd : ∀ p ∈ criticalPoints I f ∩ f ⁻¹' {c}, manifoldMorseIndex I f p ≤ d) (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧
      ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ), d < n →
        IsZero ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology R n) := by
  obtain ⟨ε, hε, hεδ, hiso⟩ := hf.exists_singularHomology_sublevelPair_iso_sigma hδ hcompact
  refine ⟨ε, hε, hεδ, fun R n hn ↦ ?_⟩
  -- No critical point of the level has index `n`, so the coproduct is empty.
  have : IsEmpty {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = n} :=
    ⟨fun p ↦ by have := hd p.val p.val.property; omega⟩
  exact ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ isEmptyElim)).of_iso (hiso R n).some

/-! ### Bands with a single critical value -/

/-- **The relative homology of a band with one critical value is free on its critical points.**
Let `f` be a Morse function and `a < c < b`, such that the band `f⁻¹[a, b]` is compact and `c` is
the only critical value of `f` in `[a, b]`. Then `Hₙ({f ≤ b}, {f ≤ a}; R)`, with coefficients in
an object `R` of an abelian category with coproducts, is the coproduct of one copy of `R` for each
critical point of index `n` on the level `c`. -/
theorem IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma (hf : IsMorse I f) {a b : ℝ}
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) {A : Type v} [Category.{w} A]
    [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ) :
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularHomology R n ≅
      ∐ fun _ : {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = n} ↦ R) := by
  have hδ : 0 < min (c - a) (b - c) := lt_min (by linarith) (by linarith)
  obtain ⟨ε, hε, hεδ, hiso⟩ := hf.exists_singularHomology_sublevelPair_iso_sigma (c := c) hδ
    (Icc_subset_and_isCompact_preimage_Icc hf.contMDiff.continuous hcompact le_rfl).2
  exact ⟨singularHomologySublevelPairIsoSymmetricBand hf.contMDiff hac hcb hcompact hcrit hε hεδ R
    n ≪≫ (hiso R n).some⟩

/-- **The Morse numbers of a band with one critical value.** Let `f` be a Morse function and
`a < c < b`, such that the band `f⁻¹[a, b]` is compact and `c` is the only critical value of `f` in
`[a, b]`. Then, for a finitely generated module `V` over a ring with rank--nullity and the strong
rank condition, such as a division ring or `ℤ`, `Hₙ({f ≤ b}, {f ≤ a}; V)` has rank `rank V` times
the number of critical points of index `n` on the level `c`. -/
theorem IsMorse.finrank_singularHomology_sublevelPair_eq (hf : IsMorse I f) {a b : ℝ}
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) {k : Type u} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{u} k] (V : ModuleCat.{u} k) [Module.Finite k V]
    (n : ℕ) :
    finrank k ((sublevelPair f (hac.trans hcb).le).singularHomology V n : ModuleCat k) =
      Nat.card {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = n} *
        finrank k V := by
  obtain ⟨e⟩ := hf.nonempty_singularHomology_sublevelPair_iso_sigma hac hcb hcompact hcrit V n
  -- The critical points on the level `c` lie in the compact band, so there are finitely many.
  have : _root_.Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) :=
    ((hf.finite_criticalPoints_inter hcompact).subset (inter_subset_inter_right _
      (preimage_mono (singleton_subset_iff.2 ⟨hac.le, hcb.le⟩)))).to_subtype
  have := Fintype.ofFinite {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = n}
  have := ModuleCat.finite_biproduct
    fun _ : {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = n} ↦ V
  have := Module.Finite.equiv (e ≪≫ (biproduct.isoCoproduct _).symm).symm.toLinearEquiv
  rw [ModuleCat.finrank_eq_sum_of_iso_sigma e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-! ### The characteristic maps of the cells -/

section CharacteristicMap

open Function Metric

variable {ι : Type u} [Finite ι] {n : ℕ} {ε : ℝ}

/-- The characteristic maps of the cells of disjoint Morse charts induce isomorphisms on the
relative homology across the level, given a strong deformation retraction of `{f ≤ c + ε}` onto
the lower sublevel with the cells attached. -/
private theorem isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_of_homotopyRel
    (hfc : Continuous f) (ψ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) {k : ι → ℕ} (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε) (hball : ∀ i, closedBall 0 √ε ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (r : C({x | f x ≤ c + ε}, ↥({x | f x ≤ c + ε} ∩ ({x | f x ≤ c - ε} ∪
      ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}))))
    (G : ((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel (ContinuousMap.id _)
      {x | (x : M) ∈ {x | f x ≤ c - ε} ∪
        ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}})
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (m : ℕ) :
    IsIso (Sigma.desc fun i : {i // k i = m} ↦ (diskBoundaryPair.{u} m).singularHomologyMap
      ((ψ i.val).morseCharacteristicPairMap (k := m) (inter_subset_left.trans (hball i.val))
        (i.property ▸ hf i.val)
        (i.property ▸ hk i.val) hε.le) R m) := by
  have hdisc (i : ι) :
      closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ i).target :=
    inter_subset_left.trans (hball i)
  have hS := sublevel_union_cells_subset_sublevel ψ hk hε hdisc hf
  let := morseRelCWComplex hfc ψ hψ k hk hε hdisc hf
  have := finite_morseRelCWComplex hfc ψ hψ k hk hε hdisc hf
  have : ∀ m, HasExactColimitsOfShape
      (Discrete (cell ({x | f x ≤ c - ε} ∪ ⋃ i, (ψ i).source ∩
        ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}) m)) A := fun m ↦
    @hasExactColimitsOfShape_discrete_finite A _ _ Abelian.hasFiniteBiproducts _
      (FiniteType.finite_cell m)
  let e := morseRelCWComplexCellEquiv hfc ψ hψ k hk hε hdisc hf m
  -- The normal form and the index bound of a chart of index `m`, with `m` in place of its index.
  have hfm (i : {i // k i = m}) : ∀ y ∈ (ψ i.val).source,
      f y = c + ∑ j, (if j.val < m then -1 else 1) * ψ i.val y j ^ 2 := by
    obtain ⟨i, rfl⟩ := i
    exact hf i
  have hkm (i : {i // k i = m}) : m ≤ n := i.property ▸ hk i.val
  have hdiscm (i : {i // k i = m}) :
      closedBall 0 √ε ∩ {y | ∀ j : Fin n, m ≤ j.val → y j = 0} ⊆ (ψ i.val).target :=
    inter_subset_left.trans (hball i.val)
  -- The characteristic map of the chart of each cell is given on the disc by the characteristic
  -- map of the cell.
  have : IsIso (Sigma.desc fun j ↦ (diskBoundaryPair.{u} m).singularHomologyMap
      ((ψ (e j).val).morseCharacteristicPairMap (k := m) (hdiscm (e j))
        (hfm (e j)) (hkm (e j)) hε.le) R m) := by
    refine isIso_sigmaDesc_singularHomologyMap_of_homotopyRel _ R
      (fun j ↦ (cellFrontier_morseRelCWComplex_subset hfc ψ hψ k hk hε hdisc hf (m + 1) j).trans
        ((skeletonLT_zero_eq_base (C := _)).symm.subset.trans (skeletonLT_mono zero_le)))
      (sublevel_mono f (a := c - ε) (b := c + ε) (by linarith)) hS
      ((ContinuousMap.inclusion inter_subset_right).comp r) (G.cast (by ext; rfl) rfl) _
      fun j w ↦ ?_
    rw [OpenPartialHomeomorph.morseCharacteristicPairMap_fst]
    exact (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply (hdiscm (e j)) (hfm (e j))
      (hkm (e j)) hε.le w).trans
        ((coe_cellDiskHom_morseRelCWComplex hfc ψ hψ k hk hε hdisc hf m j w).symm.trans
          (coe_cellDiskHom_apply j w))
  -- Reindex the cells by the charts.
  refine (Sigma.isIso_desc_comp_equiv_iff e _).1 ?_
  exact this

/-- **The characteristic maps of Morse cells give the relative homology across a level.** Let `f`
be smooth on a Hausdorff, finite-dimensional, boundaryless manifold, and let `ψ i`, for `i` in a
finite type, be charts of `M` with pairwise disjoint sources, each containing the closed ball of
radius `√(2ε)` about `0` in its target, in which `f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`.
Suppose the band `f⁻¹[c - ε, c + ε]` is compact and its critical points lie in the chart sources.
Then, in every degree `m`, the characteristic maps `(D^m, ∂D^m) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of
the cells of the charts of index `m` (`OpenPartialHomeomorph.morseCharacteristicPairMap`) induce an
isomorphism `∐_{k i = m} Hₘ(D^m, ∂D^m; R) ≅ Hₘ({f ≤ c + ε}, {f ≤ c - ε}; R)`, with coefficients in
any abelian category with coproducts. So the relative homology across the level is free on the
cells, and the summand of a cell is the image of the fundamental class of its disc pair. -/
theorem isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) {k : ι → ℕ} (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε) (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (m : ℕ) :
    IsIso (Sigma.desc fun i : {i // k i = m} ↦ (diskBoundaryPair.{u} m).singularHomologyMap
      ((ψ i.val).toOpenPartialHomeomorph.morseCharacteristicPairMap (k := m)
        (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i.val))
        (i.property ▸ hf i.val) (i.property ▸ hk i.val) hε.le) R m) := by
  obtain ⟨r, -, ⟨G⟩⟩ := exists_sublevel_union_cells_deformation hfs ψ hψ k hball hf hcompact hcrit
  exact isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_of_homotopyRel
    hfs.continuous (fun i ↦ (ψ i).toOpenPartialHomeomorph) hψ hk hε
    (fun i ↦ (hball i).trans' (closedBall_subset_closedBall (Real.sqrt_le_sqrt_two_mul ε))) hf
    r G R m

/-- **The cells of a critical level of a Morse function give its relative homology.** Let `f` be a
Morse function on a Hausdorff manifold whose band `f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`.
Then there are a width `0 < ε₀ ≤ δ` and normalized Morse charts `ψ p` with pairwise disjoint
sources, indexed by the critical points `p` on the level `f⁻¹(c)`, with `ψ p p = 0`, with the
closed ball of radius `√(2ε₀)` in the target of `ψ p`, and in which
`f = c - Σ_{i < λ} yᵢ² + Σ_{i ≥ λ} yᵢ²`, where `λ` is the Morse index of `f` at `p`, such that for
every `0 < ε ≤ ε₀` and every degree `m` the characteristic maps
`(D^m, ∂D^m) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of the cells of the critical points of index `m`
(`OpenPartialHomeomorph.morseCharacteristicPairMap`) induce an isomorphism
`∐_{λ(p) = m} Hₘ(D^m, ∂D^m; R) ≅ Hₘ({f ≤ c + ε}, {f ≤ c - ε}; R)`, with coefficients in any abelian
category with coproducts. -/
theorem IsMorse.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap
    (hf : IsMorse I f) (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε₀, 0 < ε₀ ∧ ε₀ ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0) ∧
        ∃ (hball : ∀ p, closedBall 0 √(2 * ε₀) ⊆ (ψ p).target)
          (hψf : ∀ p, ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2),
          ∀ ε (hε : 0 < ε) (_ : ε ≤ ε₀) {A : Type v} [Category.{w} A] [Abelian A]
            [HasCoproducts.{u} A] (R : A) (m : ℕ),
            IsIso (Sigma.desc fun p : {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) //
                manifoldMorseIndex I f p = m} ↦
              (diskBoundaryPair.{u} m).singularHomologyMap
                ((ψ p.val).toOpenPartialHomeomorph.morseCharacteristicPairMap (k := m)
                  (inter_subset_left.trans
                    ((closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans
                      (hball p.val)))
                  (p.property ▸ hψf p.val) (p.property ▸ manifoldMorseIndex_le_finrank) hε.le)
                R m) := by
  obtain ⟨ε₀, hε₀, hε₀δ, ψ, hψ, hψp, h⟩ := hf.exists_sublevel_union_cells_deformation hδ hcompact
  have : Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) :=
    (hf.finite_criticalPoints_inter_level hδ.le hcompact).to_subtype
  refine ⟨ε₀, hε₀, hε₀δ, ψ, hψ, fun p ↦ ⟨(hψp p).1, (hψp p).2.1⟩, fun p ↦ (hψp p).2.2.1,
    fun p ↦ (hψp p).2.2.2, fun ε hε hεε₀ {A} _ _ _ R m ↦ ?_⟩
  obtain ⟨r, -, ⟨G⟩⟩ := h ε hε hεε₀
  exact isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_of_homotopyRel
    hf.contMDiff.continuous (fun p ↦ (ψ p).toOpenPartialHomeomorph) hψ
    (fun _ ↦ manifoldMorseIndex_le_finrank) hε
    (fun p ↦ (closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans
      ((hψp p).2.2.1)) (fun p ↦ (hψp p).2.2.2) r G R m

end CharacteristicMap

end TauCeti
