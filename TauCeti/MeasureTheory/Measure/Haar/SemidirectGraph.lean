/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Topology.Algebra.Group.Semidirect.Graph
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj

/-!
# Haar measures on semidirect graph subgroups

Given topological groups `G` and `H`, a continuous group homomorphism `ι : H →* G`, and a subgroup
`U : Subgroup G` normalized by the image of `ι`, pushing a product measure `μU.prod μH` forward
along `Subgroup.semidirectGraphHomeomorph` yields:

* a right-invariant measure when `μU` and `μH` are right-invariant and the conjugation action
  `U.semidirectGraphAction ι hU h` preserves `μU`
  (`TauCeti.isMulRightInvariant_map_semidirectGraphHomeomorph`), with no s-finiteness assumption on
  `μU` or `μH`;
* a left-invariant measure when `μU` and `μH` are left-invariant, `μU` is s-finite, and the skewed
  left action is measurable (`TauCeti.isMulLeftInvariant_map_semidirectGraphHomeomorph`);
* a (left) Haar measure when `μU` and `μH` are s-finite Haar measures
  (`TauCeti.isHaarMeasure_map_semidirectGraphHomeomorph`; s-finiteness of `μH` is required because
  `μU.prod μH` is zero by definition when `μH` is not s-finite). Bi-invariance follows when the
  additional hypotheses of `TauCeti.isMulRightInvariant_map_semidirectGraphHomeomorph` hold.

If a subgroup `P` of `G` is homeomorphic to `M × N` by multiplication, for subgroups `M` and `N`
such that `M` normalizes `N`, then `P` is the image of the semidirect graph of `N` and the
inclusion of `M`, so the product of Haar measures on `M` and `N` is a Haar measure on `P`
(`TauCeti.isHaarMeasure_map_of_coe_eq_mul`). For a parabolic subgroup `P = M N` this is the left
Haar measure `dm dn`. If `m n ∈ K` implies `m ∈ K`, for a subgroup `K`, then the measure of `P ∩ K`
is the product of the measures of `M ∩ K` and `N ∩ K` (`TauCeti.measureReal_map_prod_subgroupOf`).

Additive counterparts (`isAddRightInvariant_*`, `isAddLeftInvariant_*`, `isAddHaarMeasure_*` and
`AddSubgroup.measurePreserving_semidirectGraphAction_neg_neg_prod`) are provided via
`@[to_additive]`.

When `H` is compact, `ι` is continuous and `U` is closed and locally compact, every conjugation
`U.semidirectGraphAction ι hU h` preserves every regular Haar measure on `U`
(`Subgroup.measurePreserving_semidirectGraphAction_of_compactSpace`).

With `φ = U.semidirectGraphAction ι hU`, the inversion of the semidirect graph in the coordinates
`(u, h) ↦ ι h * u` is `(u, h) ↦ (φ h u⁻¹, h⁻¹)`, which preserves `ν.prod μ` by
`MeasureTheory.Measure.measurePreserving_prod_apply_inv_inv` when `ν` and `μ` are s-finite and
invariant under inversion, `(h, u) ↦ φ h u` is measurable and every `φ h` preserves `ν`. In the
coordinates `(u, h) ↦ u * ι h`, inversion is `(u, h) ↦ (φ h⁻¹ u⁻¹, h⁻¹)`, which preserves
`ν.prod μ` under the same hypotheses
(`Subgroup.measurePreserving_semidirectGraphAction_inv_inv_prod`).

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/New/Spanning/Bessel/Average.lean` (`New.Shape.besselGraphMeasure`),
generalized here from `besselU ⋊ U(κ)` to an arbitrary subgroup `U : Subgroup G` normalized by a
continuous homomorphism `ι : H →* G` between topological groups, with arbitrary factor measures
`μU` and `μH`.

The inversion lemmas are generalised from the inversion of the measure `du dh` on the fixer
`U⁰ ι(U(κ))` of the Bessel frame in the proof of `New.RealPlace.lintegral_lintegral_gramSection_le`
in `src/New/Spanning/Bessel/SobolevBound.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), to any semidirect graph.
-/

public section

namespace TauCeti

open MeasureTheory

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] {U : Subgroup G} {ι : H →* G}
  (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) (hι : Continuous ι)
  [MeasurableSpace U] [MeasurableSpace H] [MeasurableSpace (U.semidirectGraph ι hU)]
  [BorelSpace (U.semidirectGraph ι hU)]

/-- Pushing forward `μU.prod μH` along `U.semidirectGraphHomeomorph ι hU hι` gives a
right-invariant measure when `μU` and `μH` are right-invariant and conjugation
`U.semidirectGraphAction ι hU h` preserves `μU` for every `h : H`. -/
@[to_additive
/-- Pushing forward `μU.prod μH` along `U.semidirectGraphHomeomorph ι hU hι` gives a
right-translation-invariant measure when `μU` and `μH` are right-translation-invariant and
conjugation `U.semidirectGraphAction ι hU h` preserves `μU` for every `h : H`. -/]
theorem isMulRightInvariant_map_semidirectGraphHomeomorph [OpensMeasurableSpace (U × H)]
    [MeasurableMul U] [MeasurableMul H] [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H)
    [μU.IsMulRightInvariant] [μH.IsMulRightInvariant]
    (hconj : ∀ h : H, MeasurePreserving (U.semidirectGraphAction ι hU h) μU μU) :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsMulRightInvariant := by
  by_cases hH : SFinite μH
  swap
  · rw [Measure.prod_eq_zero_of_not_sfinite hH, Measure.map_zero]
    exact ⟨fun _ ↦ Measure.map_zero _⟩
  let e := U.semidirectGraphHomeomorph ι hU hι
  refine ⟨e.surjective.forall.2 fun ⟨u', h'⟩ ↦ ?_⟩
  have h_left : MeasurePreserving (fun u : U ↦ U.semidirectGraphAction ι hU h'⁻¹ u * u') μU μU :=
    (hconj h'⁻¹).mul_right _ u'
  have h_right : MeasurePreserving (· * h') μH μH := measurePreserving_mul_right μH h'
  -- Avoid `MeasurePreserving.prod`, which needs `SFinite μU`; `map_prod_map` needs only
  -- `SFinite μH`.
  have h_prod :
      MeasurePreserving (Prod.map (fun u : U ↦ U.semidirectGraphAction ι hU h'⁻¹ u * u') (· * h'))
        (μU.prod μH) (μU.prod μH) :=
    ⟨h_left.measurable.prodMap h_right.measurable, by
      rw [← Measure.map_prod_map _ _ h_left.measurable h_right.measurable, h_left.map_eq,
        h_right.map_eq]⟩
  have h_semiconj : Function.Semiconj e
      (Prod.map (fun u : U ↦ U.semidirectGraphAction ι hU h'⁻¹ u * u') (· * h'))
      (· * e (u', h')) :=
    fun q ↦ (Subgroup.semidirectGraphHomeomorph_mul q (u', h')).symm
  exact ((e.measurable.measurePreserving _).of_semiconj h_prod h_semiconj
    (measurable_mul_const _)).map_eq

/-- Pushing forward `μU.prod μH` along `U.semidirectGraphHomeomorph ι hU hι` gives a
left-invariant measure when `μU` and `μH` are left-invariant, `μU` is s-finite, and the skewed
left action `(h, u) ↦ U.semidirectGraphAction ι hU h⁻¹ u' * u` is measurable for every `u' : U`. -/
@[to_additive
/-- Pushing forward `μU.prod μH` along `U.semidirectGraphHomeomorph ι hU hι` gives a
left-translation-invariant measure when `μU` and `μH` are left-translation-invariant, `μU` is
s-finite, and the skewed left action `(h, u) ↦ U.semidirectGraphAction ι hU (-h) u' + u` is
measurable for every `u' : U`. -/]
theorem isMulLeftInvariant_map_semidirectGraphHomeomorph [OpensMeasurableSpace (U × H)]
    [MeasurableMul H] [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H) [SFinite μU]
    [μU.IsMulLeftInvariant] [μH.IsMulLeftInvariant]
    (hmeas : ∀ u' : U,
      Measurable fun q : H × U ↦ U.semidirectGraphAction ι hU q.1⁻¹ u' * q.2) :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsMulLeftInvariant := by
  by_cases hH : SFinite μH
  swap
  · rw [Measure.prod_eq_zero_of_not_sfinite hH, Measure.map_zero]
    exact ⟨fun _ ↦ Measure.map_zero _⟩
  let e := U.semidirectGraphHomeomorph ι hU hι
  refine ⟨e.surjective.forall.2 fun ⟨u', h'⟩ ↦ ?_⟩
  have h_skew :
      MeasurePreserving (fun q : H × U ↦ (h' * q.1, U.semidirectGraphAction ι hU q.1⁻¹ u' * q.2))
        (μH.prod μU) (μH.prod μU) :=
    (measurePreserving_mul_left μH h').skew_product (hmeas u')
      (Filter.Eventually.of_forall fun k ↦
        map_mul_left_eq_self μU (U.semidirectGraphAction ι hU k⁻¹ u'))
  have h_semiconj : Function.Semiconj e
      (fun q : U × H ↦ (U.semidirectGraphAction ι hU q.2⁻¹ u' * q.1, h' * q.2))
      (e (u', h') * ·) :=
    fun q ↦ (Subgroup.semidirectGraphHomeomorph_mul (u', h') q).symm
  exact ((e.measurable.measurePreserving _).of_semiconj
    (Measure.measurePreserving_swap.comp (h_skew.comp Measure.measurePreserving_swap)) h_semiconj
    (measurable_const_mul _)).map_eq

include hι in
@[to_additive]
private theorem measurableMul_of_semidirectGraph [BorelSpace (U × H)]
    [MeasurableMul (U.semidirectGraph ι hU)] : MeasurableMul H := by
  let e := U.semidirectGraphHomeomorph ι hU hι
  have htrans {f : U.semidirectGraph ι hU → U.semidirectGraph ι hU} (hf : Measurable f)
      {g : H → H} (hfg : ∀ h : H, g h = (e.symm (f (e (1, h)))).2) : Measurable g := by
    have : g = fun h ↦ (e.symm (f (e (1, h)))).2 := funext hfg
    rw [this]
    exact measurable_snd.comp (e.symm.measurable.comp
      (hf.comp (e.measurable.comp (measurable_const.prodMk measurable_id))))
  exact
    { measurable_const_mul := fun h' ↦ htrans (measurable_const_mul (e (1, h'))) fun h ↦ by
        simp [e]
      measurable_mul_const := fun h' ↦ htrans (measurable_mul_const (e (1, h'))) fun h ↦ by
        simp [e] }

include hι in
/-- For a Borel product `U × H` and measurable multiplication on `U.semidirectGraph ι hU`, the
skewed left action `(h, u) ↦ U.semidirectGraphAction ι hU h⁻¹ u' * u` is measurable for every
`u' : U`. -/
@[to_additive
/-- For a Borel product `U × H` and measurable addition on `U.semidirectGraph ι hU`, the skewed
left action `(h, u) ↦ U.semidirectGraphAction ι hU (-h) u' + u` is measurable for every
`u' : U`. -/]
theorem _root_.Subgroup.measurable_semidirectGraphAction_inv_apply_mul [BorelSpace (U × H)]
    [MeasurableMul (U.semidirectGraph ι hU)] (u' : U) :
    Measurable fun q : H × U ↦ U.semidirectGraphAction ι hU q.1⁻¹ u' * q.2 := by
  let e := U.semidirectGraphHomeomorph ι hU hι
  have h_eq : (fun q : H × U ↦ U.semidirectGraphAction ι hU q.1⁻¹ u' * q.2) =
      fun q ↦ (e.symm (e (u', 1) * e (q.2, q.1))).1 := by
    ext q
    simp [e]
  rw [h_eq]
  exact measurable_fst.comp (e.symm.measurable.comp ((measurable_const_mul (e (u', 1))).comp
    (e.measurable.comp measurable_swap)))

/-- Pushing forward a product of s-finite Haar measures along
`U.semidirectGraphHomeomorph ι hU hι` gives a Haar measure on `U.semidirectGraph ι hU`.
S-finiteness of `μH` is required because `μU.prod μH` is zero by definition when `μH` is not
s-finite. -/
@[to_additive
/-- Pushing forward a product of s-finite additive Haar measures along
`U.semidirectGraphHomeomorph ι hU hι` gives an additive Haar measure on `U.semidirectGraph ι hU`.
S-finiteness of `μH` is required because `μU.prod μH` is zero by definition when `μH` is not
s-finite. -/]
theorem isHaarMeasure_map_semidirectGraphHomeomorph [BorelSpace (U × H)]
    [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H) [SFinite μU] [SFinite μH]
    [μU.IsHaarMeasure] [μH.IsHaarMeasure] :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsHaarMeasure :=
  let e := U.semidirectGraphHomeomorph ι hU hι
  have := measurableMul_of_semidirectGraph hU hι
  have := e.continuous.isOpenPosMeasure_map (μ := μU.prod μH) e.surjective
  have := Measure.IsFiniteMeasureOnCompacts.map (μU.prod μH) e
  have := isMulLeftInvariant_map_semidirectGraphHomeomorph hU hι μU μH
    (Subgroup.measurable_semidirectGraphAction_inv_apply_mul hU hι)
  {}

/-- **Haar measure on a product `P = M N` of subgroups.** Let `M` normalize `N` and let
multiplication be a homeomorphism `e` from `M × N` onto the subgroup `P`. Then the image of the
product of Haar measures on `M` and `N` is a (left) Haar measure on `P`. -/
@[to_additive
/-- **Haar measure on a sum `P = M + N` of additive subgroups.** Let `M` normalize `N` and let
addition be a homeomorphism `e` from `M × N` onto the additive subgroup `P`. Then the image of the
product of additive Haar measures on `M` and `N` is a (left) additive Haar measure on `P`. -/]
theorem isHaarMeasure_map_of_coe_eq_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {M N P : Subgroup G} (hMN : M ≤ Subgroup.normalizer (N : Set G)) (e : M × N ≃ₜ P)
    (he : ∀ p, (e p : G) = p.1 * p.2) (μM : Measure M) (μN : Measure N) [SFinite μM] [SFinite μN]
    [μM.IsHaarMeasure] [μN.IsHaarMeasure] : ((μM.prod μN).map e).IsHaarMeasure := by
  -- The first projection is an isomorphism from the semidirect graph of `N` and `M → G` onto `P`.
  have hN (m : M) : M.subtype m ∈ Subgroup.normalizer (N : Set G) := hMN m.property
  let E := N.semidirectGraphHomeomorph M.subtype hN continuous_subtypeVal
  let ψ := E.symm.trans ((Homeomorph.prodComm N M).trans e)
  have hψ (s) : (ψ s : G) = (s : G × M).1 := by
    obtain ⟨p, rfl⟩ := E.surjective s
    simpa [ψ, he] using congrArg Prod.fst
      (Subgroup.semidirectGraphHomeomorph_apply_val (U := N) (ι := M.subtype) (q := p)).symm
  let φ : N.semidirectGraph M.subtype hN ≃* P :=
    { ψ with map_mul' s t := Subtype.ext (by simp [hψ]) }
  have := isHaarMeasure_map_semidirectGraphHomeomorph hN continuous_subtypeVal μN μM
  convert φ.isHaarMeasure_map ((μN.prod μM).map E) ψ.continuous ψ.symm.continuous using 1
  rw [← Measure.prod_swap, Measure.map_map e.measurable measurable_swap,
    Measure.map_map (g := φ) ψ.measurable E.measurable]
  congr 1
  ext p
  simp [φ, ψ]

/-- **The measure of `P ∩ K` in the coordinates `P = M N`.** Let multiplication be a measurable
equivalence `e` from `M × N` onto the subgroup `P`, and let `K` be a subgroup such that `m n ∈ K`
implies `m ∈ K`. For the image on `P` of a product measure, the measure of `P ∩ K` is the product of
the measures of `M ∩ K` and `N ∩ K`. -/
@[to_additive measureReal_map_prod_addSubgroupOf
/-- **The measure of `P ∩ K` in the coordinates `P = M + N`.** Let addition be a measurable
equivalence `e` from `M × N` onto the additive subgroup `P`, and let `K` be an additive subgroup
such that `m + n ∈ K` implies `m ∈ K`. For the image on `P` of a product measure, the measure of
`P ∩ K` is the product of the measures of `M ∩ K` and `N ∩ K`. -/]
theorem measureReal_map_prod_subgroupOf {G : Type*} [Group G] [MeasurableSpace G]
    {M N P K : Subgroup G} (e : M × N ≃ᵐ P) (he : ∀ p, (e p : G) = p.1 * p.2)
    (hK : ∀ (m : M) (n : N), (m * n : G) ∈ K → (m : G) ∈ K) (μM : Measure M) (μN : Measure N)
    [SFinite μN] : ((μM.prod μN).map e).real (K.subgroupOf P) =
      μM.real (K.subgroupOf M) * μN.real (K.subgroupOf N) := by
  rw [← measureReal_prod_prod, measureReal_def, measureReal_def, e.map_apply]
  congr 2
  ext p
  simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_subgroupOf, Set.mem_prod, he]
  exact ⟨fun h ↦ ⟨hK _ _ h, (K.mul_mem_cancel_left (hK _ _ h)).1 h⟩, fun h ↦ mul_mem h.1 h.2⟩

end TauCeti

/-! ### Conjugation by a compact group -/

open MeasureTheory

namespace Subgroup

/-- **Conjugation by a compact group preserves Haar measures.** Let `U` be a closed, locally
compact subgroup of a topological group `G`, normalised by the image of a continuous homomorphism
`ι : H →* G` from a compact group `H`. Then for every `h : H`, the conjugation
`U.semidirectGraphAction ι hU h` preserves every regular Haar measure `ν` on `U`. -/
theorem measurePreserving_semidirectGraphAction_of_compactSpace {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [CompactSpace H]
    {U : Subgroup G} [IsClosed (U : Set G)] [LocallyCompactSpace U] [MeasurableSpace U]
    [BorelSpace U] {ι : H →* G} (hι : Continuous ι)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) (ν : Measure U) [ν.IsHaarMeasure]
    [ν.Regular] (h : H) : MeasurePreserving (U.semidirectGraphAction ι hU h) ν ν := by
  have hT : ι.range ≤ Subgroup.normalizer (U : Set G) := by
    rintro _ ⟨h, rfl⟩
    exact hU h
  have h_mp := Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem ν hT
    (isCompact_range hι) (fun t ht ↦ ⟨1, one_mem _, by simpa using ht⟩)
    (MonoidHom.mem_range.2 ⟨h, rfl⟩)
  convert h_mp using 1
  ext u
  simp [Subgroup.semidirectGraphAction_apply_val]

end Subgroup

/-! ### Inversion in a semidirect graph -/

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace H] [MeasurableInv H] {U : Subgroup G}
  [MeasurableSpace U] [MeasurableInv U] {ι : H →* G}
  {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {ν : Measure U} {μ : Measure H}
  [SFinite ν] [SFinite μ] [ν.IsInvInvariant] [μ.IsInvInvariant]

/-- **Inversion in a semidirect graph preserves product measures.** Let `φ` be the action of `H` on
`U` by conjugation through `ι`, measurable as a function of both arguments. If `ν` on `U` and `μ`
on `H` are s-finite, `ν` is invariant under inversion and under every `φ h`, and `μ` is invariant
under inversion, then `(u, h) ↦ (φ h⁻¹ u⁻¹, h⁻¹)`, the inversion of the semidirect graph in the
coordinates `(u, h) ↦ u * ι h`, preserves `ν.prod μ`. In the coordinates `(u, h) ↦ ι h * u`, use
`MeasureTheory.Measure.measurePreserving_prod_apply_inv_inv` with `φ` directly. -/
@[to_additive AddSubgroup.measurePreserving_semidirectGraphAction_neg_neg_prod
/-- **Negation in a semidirect graph preserves product measures.** Let `φ` be the action of `H` on
`U` by conjugation through `ι`, measurable as a function of both arguments. If `ν` on `U` and `μ`
on `H` are s-finite, `ν` is invariant under negation and under every `φ h`, and `μ` is invariant
under negation, then `(u, h) ↦ (φ (-h) (-u), -h)`, the negation of the semidirect graph in the
coordinates `(u, h) ↦ u + ι h`, preserves `ν.prod μ`. -/]
theorem measurePreserving_semidirectGraphAction_inv_inv_prod
    (hmeas : Measurable fun p : H × U ↦ U.semidirectGraphAction ι hU p.1 p.2)
    (hν : ∀ h, MeasurePreserving (U.semidirectGraphAction ι hU h) ν ν) :
    MeasurePreserving (fun q : U × H ↦ (U.semidirectGraphAction ι hU q.2⁻¹ q.1⁻¹, q.2⁻¹))
      (ν.prod μ) (ν.prod μ) :=
  Measure.measurePreserving_prod_apply_inv_inv (φ := fun h ↦ U.semidirectGraphAction ι hU h⁻¹)
    (hmeas.comp ((measurable_inv.comp measurable_fst).prodMk measurable_snd)) fun h ↦ hν h⁻¹

end Subgroup
