/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Semidirect graph subgroups and their bi-invariant Haar measures

Given groups `G` and `H`, a group homomorphism `ι : H →* G`, and a subgroup `U : Subgroup G`
normalized by the image of `ι`, the semidirect graph subgroup
`Subgroup.semidirectGraph U ι hU : Subgroup (G × H)` consists of all pairs `(g, h)` with
`(ι h)⁻¹ * g ∈ U` (equivalently `g * (ι h)⁻¹ ∈ U`,
`Subgroup.mem_semidirectGraph_iff_mul_inv_mem`). This realizes the semidirect product `U ⋊ H`
directly inside `G × H`, inheriting its subgroup topology and Borel measurable structure.

When `G` is a topological group and `ι` is continuous, `Subgroup.semidirectGraphHomeomorph`
identifies `U × H` homeomorphically with `U.semidirectGraph ι hU` via `(u, h) ↦ (ι h * u, h)`.
Pushing a product measure `μU.prod μH` forward along this homeomorphism gives a right-invariant
measure when `μU` and `μH` are right-invariant and conjugation by `ι h⁻¹` preserves `μU`
(`TauCeti.isMulRightInvariant_map_semidirectGraphHomeomorph`), a left-invariant measure when `μU`
and `μH` are left-invariant, `μU` is s-finite, and the skewed left action is measurable
(`TauCeti.isMulLeftInvariant_map_semidirectGraphHomeomorph`), and a Haar measure when `μU` and `μH`
are s-finite Haar measures (`TauCeti.isHaarMeasure_map_semidirectGraphHomeomorph`; s-finiteness of
`μH` is required because `μU.prod μH` is zero by definition when `μH` is not s-finite).

## Main definitions and results

* `Subgroup.semidirectGraph`: the subgroup `{(g, h) ∈ G × H | (ι h)⁻¹ * g ∈ U}` of `G × H`.
* `Subgroup.mem_semidirectGraph`, `Subgroup.mem_semidirectGraph_iff_mul_inv_mem`: membership
  characterizations of `U.semidirectGraph ι hU`.
* `Subgroup.isClosed_semidirectGraph`: closedness when `U` is closed and `ι` is continuous.
* `Subgroup.semidirectGraphHomeomorph`: the coordinate homeomorphism
  `U × H ≃ₜ U.semidirectGraph ι hU`, `(u, h) ↦ (ι h * u, h)`.
* `TauCeti.isMulRightInvariant_map_semidirectGraphHomeomorph`,
  `TauCeti.isMulLeftInvariant_map_semidirectGraphHomeomorph`,
  `TauCeti.isHaarMeasure_map_semidirectGraphHomeomorph`: right-invariance, left-invariance, and
  Haar measure properties of the pushforward of `μU.prod μH` along
  `U.semidirectGraphHomeomorph ι hU hι`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/New/Spanning/Bessel/Average.lean` (`New.Shape.besselGraph`,
`New.Shape.besselGraphChart`, `New.Shape.besselGraphMeasure`), generalized here from the Bessel
unipotent subgroup `besselU ⋊ U(κ)` to an arbitrary subgroup `U : Subgroup G` normalized by a
continuous homomorphism `ι : H →* G` between topological groups, with arbitrary factor measures
`μU` and `μH`.
-/

public section

namespace Subgroup

section Group

variable {G H : Type*} [Group G] [Group H]

/-- The semidirect graph subgroup `{(g, h) ∈ G × H | (ι h)⁻¹ * g ∈ U}` associated to a
homomorphism `ι : H →* G` whose image normalizes `U : Subgroup G`. -/
def semidirectGraph (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) : Subgroup (G × H) :=
  .ofDiv {s : G × H | (ι s.2)⁻¹ * s.1 ∈ U} ⟨1, by simp⟩ fun s hs t ht ↦ by
    have hconj : ι t.2 * ((ι s.2)⁻¹ * s.1 * ((ι t.2)⁻¹ * t.1)⁻¹) * (ι t.2)⁻¹ ∈ U :=
      (Subgroup.mem_normalizer_iff.1 (hU t.2) _).1 (U.mul_mem hs (U.inv_mem ht))
    simpa [mul_assoc] using hconj

/-- Membership in `U.semidirectGraph ι hU`. -/
@[simp]
theorem mem_semidirectGraph {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {s : G × H} :
    s ∈ U.semidirectGraph ι hU ↔ (ι s.2)⁻¹ * s.1 ∈ U :=
  Iff.rfl

/-- Since `ι` normalizes `U`, `(g, h)` lies in `U.semidirectGraph ι hU` if and only if
`g * (ι h)⁻¹ ∈ U`. -/
theorem mem_semidirectGraph_iff_mul_inv_mem {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {s : G × H} :
    s ∈ U.semidirectGraph ι hU ↔ s.1 * (ι s.2)⁻¹ ∈ U := by
  rw [mem_semidirectGraph, Subgroup.mem_normalizer_iff.1 (hU s.2), ← mul_assoc, mul_inv_cancel,
    one_mul]

end Group

section Topology

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H]

/-- The semidirect graph subgroup of a closed subgroup along a continuous homomorphism is
closed. -/
theorem isClosed_semidirectGraph {U : Subgroup G} {ι : H →* G}
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G))
    (hU_closed : IsClosed (U : Set G)) (hι : Continuous ι) :
    IsClosed (U.semidirectGraph ι hU : Set (G × H)) :=
  hU_closed.preimage ((hι.comp continuous_snd).inv.mul continuous_fst)

/-- The coordinate homeomorphism `(u, h) ↦ (ι h * u, h)` from `U × H` onto
`U.semidirectGraph ι hU`, with inverse `(g, h) ↦ ((ι h)⁻¹ * g, h)`. -/
def semidirectGraphHomeomorph (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) (hι : Continuous ι) :
    U × H ≃ₜ U.semidirectGraph ι hU where
  toFun q := ⟨(ι q.2 * q.1.val, q.2), by simp⟩
  invFun s := (⟨(ι s.val.2)⁻¹ * s.val.1, s.property⟩, s.val.2)
  left_inv q := by ext <;> simp
  right_inv s := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of `Subgroup.semidirectGraphHomeomorph`. -/
@[simp]
theorem semidirectGraphHomeomorph_apply {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} (q : U × H) :
    (U.semidirectGraphHomeomorph ι hU hι q).val = (ι q.2 * q.1.val, q.2) := by
  simp [semidirectGraphHomeomorph]

/-- Evaluation of the inverse of `Subgroup.semidirectGraphHomeomorph`. -/
@[simp]
theorem semidirectGraphHomeomorph_symm_apply {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι}
    (s : U.semidirectGraph ι hU) :
    (U.semidirectGraphHomeomorph ι hU hι).symm s =
      (⟨(ι s.val.2)⁻¹ * s.val.1, mem_semidirectGraph.1 s.property⟩, s.val.2) := by
  simp [semidirectGraphHomeomorph]

end Topology

end Subgroup

namespace TauCeti

open MeasureTheory

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] {U : Subgroup G} {ι : H →* G}
  (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) (hι : Continuous ι)
  [MeasurableSpace U] [MeasurableSpace H] [MeasurableSpace (U.semidirectGraph ι hU)]
  [BorelSpace (U.semidirectGraph ι hU)]

/-- Pushing forward `μU.prod μH` along `U.semidirectGraphHomeomorph ι hU hι` gives a
right-invariant measure when `μU` and `μH` are right-invariant and conjugation by `ι h⁻¹` preserves
`μU` for every `h : H`. -/
theorem isMulRightInvariant_map_semidirectGraphHomeomorph [OpensMeasurableSpace (U × H)]
    [MeasurableMul U] [MeasurableMul H] [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H)
    [μU.IsMulRightInvariant] [μH.IsMulRightInvariant]
    (hconj : ∀ h : H,
      MeasurePreserving
        (fun u : U ↦ (⟨ι h⁻¹ * u * (ι h⁻¹)⁻¹,
          (Subgroup.mem_normalizer_iff.1 (hU h⁻¹) u).1 u.property⟩ : U)) μU μU) :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsMulRightInvariant := by
  by_cases hH : SFinite μH
  swap
  · rw [Measure.prod_eq_zero_of_not_sfinite hH, Measure.map_zero]
    exact ⟨fun _ ↦ Measure.map_zero _⟩
  let e := U.semidirectGraphHomeomorph ι hU hι
  refine ⟨e.surjective.forall.2 fun ⟨u', h'⟩ ↦ ?_⟩
  let conj (u : U) : U := ⟨ι h'⁻¹ * u * (ι h'⁻¹)⁻¹,
    (Subgroup.mem_normalizer_iff.1 (hU h'⁻¹) u).1 u.property⟩
  have h_left : MeasurePreserving (conj · * u') μU μU := (hconj h').mul_right _ u'
  have h_right : MeasurePreserving (· * h') μH μH := measurePreserving_mul_right μH h'
  have h_prod : MeasurePreserving (Prod.map (conj · * u') (· * h')) (μU.prod μH) (μU.prod μH) :=
    ⟨h_left.measurable.prodMap h_right.measurable, by
      rw [← Measure.map_prod_map _ _ h_left.measurable h_right.measurable, h_left.map_eq,
        h_right.map_eq]⟩
  have h_semiconj : Function.Semiconj e (Prod.map (conj · * u') (· * h')) (· * e (u', h')) :=
    fun q ↦ Subtype.ext (by simp [e, conj, mul_assoc])
  exact ((e.measurable.measurePreserving _).of_semiconj h_prod h_semiconj
    (measurable_mul_const _)).map_eq

/-- Pushing forward `μU.prod μH` along `U.semidirectGraphHomeomorph ι hU hι` gives a
left-invariant measure when `μU` and `μH` are left-invariant and the skewed left action
`(h, u) ↦ (ι h⁻¹ * u' * (ι h⁻¹)⁻¹) * u` is measurable for every `u' : U`. -/
theorem isMulLeftInvariant_map_semidirectGraphHomeomorph [OpensMeasurableSpace (U × H)]
    [MeasurableMul H] [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H) [SFinite μU]
    [μU.IsMulLeftInvariant] [μH.IsMulLeftInvariant]
    (hmeas : ∀ u' : U,
      Measurable fun q : H × U ↦
        (⟨ι q.1⁻¹ * u' * (ι q.1⁻¹)⁻¹,
          (Subgroup.mem_normalizer_iff.1 (hU q.1⁻¹) u').1 u'.property⟩ : U) * q.2) :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsMulLeftInvariant := by
  by_cases hH : SFinite μH
  swap
  · rw [Measure.prod_eq_zero_of_not_sfinite hH, Measure.map_zero]
    exact ⟨fun _ ↦ Measure.map_zero _⟩
  let e := U.semidirectGraphHomeomorph ι hU hι
  refine ⟨e.surjective.forall.2 fun ⟨u', h'⟩ ↦ ?_⟩
  let c (k : H) : U := ⟨ι k⁻¹ * u' * (ι k⁻¹)⁻¹,
    (Subgroup.mem_normalizer_iff.1 (hU k⁻¹) u').1 u'.property⟩
  have h_skew : MeasurePreserving (fun q : H × U ↦ (h' * q.1, c q.1 * q.2))
      (μH.prod μU) (μH.prod μU) :=
    (measurePreserving_mul_left μH h').skew_product (hmeas u')
      (Filter.Eventually.of_forall fun k ↦ map_mul_left_eq_self μU (c k))
  have h_semiconj : Function.Semiconj e (fun q : U × H ↦ (c q.2 * q.1, h' * q.2))
      (e (u', h') * ·) :=
    fun q ↦ Subtype.ext (by simp [e, c, mul_assoc])
  exact ((e.measurable.measurePreserving _).of_semiconj
    (Measure.measurePreserving_swap.comp (h_skew.comp Measure.measurePreserving_swap)) h_semiconj
    (measurable_const_mul _)).map_eq

/-- Pushing forward a product of s-finite Haar measures along
`U.semidirectGraphHomeomorph ι hU hι` gives a Haar measure on `U.semidirectGraph ι hU`.
S-finiteness of `μH` is required because `μU.prod μH` is zero by definition when `μH` is not
s-finite. -/
theorem isHaarMeasure_map_semidirectGraphHomeomorph [BorelSpace (U × H)]
    [MeasurableMul (U.semidirectGraph ι hU)]
    (μU : Measure U) (μH : Measure H) [SFinite μU] [SFinite μH]
    [μU.IsHaarMeasure] [μH.IsHaarMeasure] :
    ((μU.prod μH).map (U.semidirectGraphHomeomorph ι hU hι)).IsHaarMeasure := by
  let e := U.semidirectGraphHomeomorph ι hU hι
  have : MeasurableMul H :=
    { measurable_const_mul := fun h' ↦ by
        have h_eq : (fun h : H ↦ h' * h) =
            fun h ↦ (e.symm (e (1, h') * e (1, h))).2 := by
          ext h; simp [e]
        rw [h_eq]
        exact measurable_snd.comp (e.symm.measurable.comp ((measurable_const_mul (e (1, h'))).comp
          (e.measurable.comp (measurable_const.prodMk measurable_id))))
      measurable_mul_const := fun h' ↦ by
        have h_eq : (fun h : H ↦ h * h') =
            fun h ↦ (e.symm (e (1, h) * e (1, h'))).2 := by
          ext h; simp [e]
        rw [h_eq]
        exact measurable_snd.comp (e.symm.measurable.comp ((measurable_mul_const (e (1, h'))).comp
          (e.measurable.comp (measurable_const.prodMk measurable_id)))) }
  have hmeas (u' : U) : Measurable fun q : H × U ↦
      (⟨ι q.1⁻¹ * u' * (ι q.1⁻¹)⁻¹,
        (Subgroup.mem_normalizer_iff.1 (hU q.1⁻¹) u').1 u'.property⟩ : U) * q.2 := by
    have h_eq : (fun q : H × U ↦
        (⟨ι q.1⁻¹ * u' * (ι q.1⁻¹)⁻¹,
          (Subgroup.mem_normalizer_iff.1 (hU q.1⁻¹) u').1 u'.property⟩ : U) * q.2) =
        fun q ↦ (e.symm (e (u', 1) * e (q.2, q.1))).1 := by
      ext q; simp [e, mul_assoc]
    rw [h_eq]
    exact measurable_fst.comp (e.symm.measurable.comp ((measurable_const_mul (e (u', 1))).comp
      (e.measurable.comp measurable_swap)))
  have := e.continuous.isOpenPosMeasure_map (μ := μU.prod μH) e.surjective
  have := Measure.IsFiniteMeasureOnCompacts.map (μU.prod μH) e
  have := isMulLeftInvariant_map_semidirectGraphHomeomorph hU hι μU μH hmeas
  exact {}

end TauCeti
