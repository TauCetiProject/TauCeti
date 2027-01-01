/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.VerticalGeneralization
import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup

/-!
# Continuous points along a ring map with dense image

Let `φ : A →+* B` be a ring homomorphism with dense image into a ring `B` whose addition is
separately continuous, the prototype being the completion map `A → Â`. A continuous point `w` of
`Spv B` is locally constant off its support, so each nonzero value of `w` is already attained on
the image of `φ` (`TauCeti.ValuationSpectrum.IsContinuous.exists_valuation_map_eq`). This file
draws four consequences, comparing `w` with its pullback `comap φ w`.

* **Rank.** If `comap φ w` has rank at most one, so does `w`
  (`TauCeti.ValuationSpectrum.isRankLeOne_of_isRankLeOne_comap`): the map from the value group
  of the pullback to that of `w` is onto, as every value of `w` is a value on the image of `φ`.
* **Supports.** If `w ⤳ w'` are continuous and their pullbacks have the same support, then `w`
  and `w'` have the same support (`TauCeti.ValuationSpectrum.supp_eq_of_specializes_of_denseRange`).
  Suppose `w'(y) = 0 ≠ w(y)`. Approximating `y` from the image of `φ` keeps `w(y)` and makes `w'`
  as small as desired, and `comap φ w` coarsens `comap φ w'`; this forces `w(φ c) ≥ 1` whenever
  `w(φ c) ≠ 0`. Then `w` vanishes on the open set `{z : w(z) < 1}`, and an element `φ b` with
  `w(φ b - y) < 1` has `w(φ b) = w(y) ≠ 0` but `w'(φ b) = 0`, against the equality of supports
  on `A`.
* **Specialization.** If `comap φ w ⤳ comap φ w'` for continuous points `w` and `w'`, then
  `w ⤳ w'`
  (`TauCeti.ValuationSpectrum.IsContinuous.specializes_of_comap_specializes_of_denseRange`).
* **Injectivity.** So a continuous point is determined by its pullback
  (`TauCeti.ValuationSpectrum.IsContinuous.eq_of_comap_eq_of_denseRange`).

The first three facts are what is needed to see that a vertical generization of rank at most one of
a point of `Spa(A, A⁺)` lifts to `Spa(Â, Â⁺)` with the same properties, so that Gleason's olivine
spectrum is unchanged by completion.

## Main results

* `TauCeti.ValuationSpectrum.IsContinuous.exists_valuation_map_eq`: a nonzero value of a
  continuous point is attained on the image of `φ`, arbitrarily close to any given element.
* `TauCeti.ValuationSpectrum.isRankLeOne_of_isRankLeOne_comap`: rank at most one ascends from the
  pullback.
* `TauCeti.ValuationSpectrum.supp_eq_of_specializes_of_denseRange`: equality of supports ascends
  from the pullbacks of a specialization of continuous points.
* `TauCeti.ValuationSpectrum.IsContinuous.specializes_of_comap_specializes_of_denseRange`:
  specialization of continuous points follows from specialization of their pullbacks.
* `TauCeti.ValuationSpectrum.IsContinuous.eq_of_comap_eq_of_denseRange`: continuous points with
  the same pullback are equal.

## References

* I. Gleason, *Specialization maps for Scholze's category of diamonds*, arXiv:2012.05483,
  §2.2, Proposition 2.10.
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology

variable {A B : Type*} [CommRing A] [CommRing B] [TopologicalSpace B] [SeparatelyContinuousAdd B]
  {φ : A →+* B}

/-- **A continuous point takes its nonzero values on a dense image.** If `w(b) ≠ 0`, every
neighbourhood of `b` contains an element `φ a` of the image of a ring map with dense image with
`w(φ a) = w(b)`. -/
theorem IsContinuous.exists_valuation_map_eq {w : Spv B} (hw : w.IsContinuous)
    (hφ : DenseRange φ) {b : B} (hb : w.valuation b ≠ 0) {N : Set B} (hN : N ∈ 𝓝 b) :
    ∃ a : A, φ a ∈ N ∧ w.valuation (φ a) = w.valuation b := by
  obtain ⟨_, ⟨haN, ha⟩, a, rfl⟩ := mem_closure_iff_nhds.mp (hφ b) _
    (Filter.inter_mem hN (((isContinuous_def w).mp hw).eventually_eq hb))
  exact ⟨a, haN, ha⟩

/-- **Rank at most one ascends along a map with dense image.** A continuous point of `Spv B`
whose pullback along a ring map with dense image has rank at most one has rank at most one
itself. This is a converse of `TauCeti.ValuationSpectrum.isRankLeOne_comap`. -/
theorem isRankLeOne_of_isRankLeOne_comap (hφ : DenseRange φ) {w : Spv B} (hw : w.IsContinuous)
    (h : @ValuativeRel.IsRankLeOne A _ (comap φ w).toValuativeRel) :
    @ValuativeRel.IsRankLeOne B _ w.toValuativeRel := by
  let := w.toValuativeRel
  let := (comap φ w).toValuativeRel
  let := φ.toAlgebra
  have : ValuativeExtension A B :=
    ⟨fun {a₁ a₂} ↦ by rw [RingHom.algebraMap_toAlgebra, ← comap_vle]⟩
  -- the value groups are compared along `φ`; every value of `w` is attained on the image of `φ`
  refine ValuativeRel.IsRankLeOne.of_surjective_mapValueGroupWithZero (A := A)
    (ValuativeExtension.mapValueGroupWithZero_surjective_of_forall_exists_veq fun b ↦ ?_)
  simp only [RingHom.algebraMap_toAlgebra, (ValuativeRel.valuation B).veq_iff_eq, ← valuation_def]
  rcases eq_or_ne (w.valuation b) 0 with hb | hb
  · exact ⟨0, by rw [map_zero, map_zero, hb]⟩
  · obtain ⟨a, -, ha⟩ := hw.exists_valuation_map_eq hφ hb Filter.univ_mem
    exact ⟨a, ha⟩

/-- **Equality of supports ascends along a map with dense image.** If `w ⤳ w'` are continuous
points of `Spv B` whose pullbacks along a ring map with dense image have the same support, then
`w` and `w'` have the same support. -/
theorem supp_eq_of_specializes_of_denseRange (hφ : DenseRange φ) {w w' : Spv B}
    (hw : w.IsContinuous) (hw' : w'.IsContinuous) (h : w ⤳ w')
    (hsupp : (comap φ w).supp = (comap φ w').supp) : w.supp = w'.supp := by
  -- `w` lies in each basic open `{w'(y) ≠ 0}` containing `w'`
  have hne {y : B} (hy : w'.valuation y ≠ 0) : w.valuation y ≠ 0 :=
    ((mem_basicOpen_iff_valuation 0 y w).mp (h.mem_open (isOpen_basicOpen 0 y)
      ((mem_basicOpen_iff_valuation 0 y w').mpr ⟨by simp, hy⟩))).2
  -- on the image of `φ` both points have the same zeros, and `w` coarsens `w'`
  have hzero (a : A) : w.valuation (φ a) = 0 ↔ w'.valuation (φ a) = 0 := by
    rw [← mem_supp_iff_valuation_eq_zero, ← mem_supp_iff_valuation_eq_zero, ← Ideal.mem_comap,
      ← Ideal.mem_comap, ← supp_comap, ← supp_comap, hsupp]
  have hle {f g : A} (hfg : w'.valuation (φ f) ≤ w'.valuation (φ g)) :
      w.valuation (φ f) ≤ w.valuation (φ g) := by
    rw [valuation_map_le_iff rfl] at hfg ⊢
    exact valuation_le_of_specializes_of_supp_eq (h.map (continuous_comap φ)) hsupp hfg
  refine le_antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
  · rw [mem_supp_iff_valuation_eq_zero] at hy ⊢
    by_contra hy'
    exact hne hy' hy
  rw [mem_supp_iff_valuation_eq_zero] at hy ⊢
  by_contra hy0
  have hw₀ := (isContinuous_def w).mp hw
  -- first, `w(φ c) ≥ 1` as soon as `w(φ c) ≠ 0`: approximate `y` by `φ b₂` with `w(φ b₂) = w(y)`
  -- and `w'(φ b₂) < w'(φ (b₁ c))`, where `w(φ b₁) = w(y)`; then `w(y) ≤ w(y) w(φ c)`
  have hge {c : A} (hc : w.valuation (φ c) ≠ 0) : 1 ≤ w.valuation (φ c) := by
    obtain ⟨b₁, -, hb₁⟩ := hw.exists_valuation_map_eq hφ hy0 Filter.univ_mem
    have hb₁c : w'.valuation (φ (b₁ * c)) ≠ 0 := by
      rw [Ne, ← hzero, map_mul, map_mul, hb₁]
      exact mul_ne_zero hy0 hc
    obtain ⟨b₂, hb₂, hb₂y⟩ := hw.exists_valuation_map_eq hφ hy0
      ((Valuation.isContinuous_def.mp ((isContinuous_def w').mp hw') (φ (b₁ * c))).mem_nhds
        (by rw [Set.mem_ofPred_eq, hy]; exact pos_iff_ne_zero.mpr hb₁c))
    rw [Set.mem_ofPred_eq] at hb₂
    have := hle hb₂.le
    rw [hb₂y, map_mul, map_mul, hb₁] at this
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (pos_iff_ne_zero.mpr hy0)
  -- so `w` vanishes wherever it is below `1`
  have hzero_of_lt {z : B} (hz : w.valuation z < 1) : w.valuation z = 0 := by
    by_contra hz0
    obtain ⟨c, -, hc⟩ := hw.exists_valuation_map_eq hφ hz0 Filter.univ_mem
    exact (hge (by rwa [hc])).not_gt (by rwa [hc])
  -- an element `φ b` with `w(φ b - y) < 1` then has `w(φ b) ≠ 0` but `w'(φ b) = 0`
  obtain ⟨b, hb, hby⟩ := hw.exists_valuation_map_eq hφ hy0
    (hw₀.sub_lt_mem_nhds y (b := 1) (by simp))
  replace hb : w.valuation (φ b - y) < 1 := by simpa using hb
  have hb' : w'.valuation (φ b - y) = 0 := by
    by_contra hb'
    exact hne hb' (hzero_of_lt hb)
  have : w'.valuation (φ b) = 0 := by
    rw [← sub_add_cancel (φ b) y]
    exact le_antisymm ((w'.valuation.map_add _ _).trans (by simp [hb', hy])) zero_le
  exact hy0 (hby.symm.trans ((hzero b).mpr this))

/-- **Specialization of continuous points is detected on a dense image.** If the pullbacks of two
continuous points of `Spv B` along a ring map with dense image specialize, so do the points. -/
theorem IsContinuous.specializes_of_comap_specializes_of_denseRange {w w' : Spv B}
    (hw : w.IsContinuous) (hw' : w'.IsContinuous) (hφ : DenseRange φ)
    (h : ValuationSpectrum.comap φ w ⤳ ValuationSpectrum.comap φ w') : w ⤳ w' := by
  -- on the image of `φ` the comparisons at `w'` hold at `w`
  have key {a b : A} (hab : w'.valuation (φ a) ≤ w'.valuation (φ b))
      (hb : w'.valuation (φ b) ≠ 0) :
      w.valuation (φ a) ≤ w.valuation (φ b) ∧ w.valuation (φ b) ≠ 0 := by
    have hmem := h.mem_open (isOpen_basicOpen a b)
      ((mem_basicOpen_iff_valuation a b _).mpr ⟨(valuation_map_le_iff rfl a b).mp hab, by
        rwa [Ne, ← valuation_map_eq_zero_iff rfl]⟩)
    rw [mem_basicOpen_iff_valuation] at hmem
    exact ⟨(valuation_map_le_iff rfl a b).mpr hmem.1, by
      rw [Ne, valuation_map_eq_zero_iff rfl]; exact hmem.2⟩
  have near {x : Spv B} (hx : x.IsContinuous) {b c : B} (hc : x.valuation b < x.valuation c) :
      {z | x.valuation z < x.valuation c} ∈ 𝓝 b :=
    (Valuation.isContinuous_def.mp ((isContinuous_def x).mp hx) c).mem_nhds hc
  refine specializes_of_forall_mem_basicOpen fun f s hfs ↦ ?_
  rw [mem_basicOpen_iff_valuation] at hfs ⊢
  obtain ⟨hfs, hs'⟩ := hfs
  have hs : w.valuation s ≠ 0 := fun hs ↦ by
    obtain ⟨c, -, hc⟩ := hw'.exists_valuation_map_eq hφ hs' Filter.univ_mem
    have hc0 := (key le_rfl (hc ▸ hs')).2
    obtain ⟨d, hd, hds⟩ := hw'.exists_valuation_map_eq hφ hs'
      (near hw (hs ▸ pos_iff_ne_zero.mpr hc0))
    exact (key (hc.trans hds.symm).le (hds ▸ hs')).1.not_gt hd
  refine ⟨?_, hs⟩
  by_contra! hsf
  -- approximate `s` for both points at once, and then `f`
  obtain ⟨b, hb, hbs⟩ := hw'.exists_valuation_map_eq hφ hs'
    (((isContinuous_def w).mp hw).eventually_eq hs)
  have hf : ∀ᶠ z in 𝓝 f, w'.valuation z ≤ w'.valuation s := by
    rcases hfs.lt_or_eq with hlt | heq
    · have hlt' : ∀ᶠ z in 𝓝 f, w'.valuation z < w'.valuation s := near hw' hlt
      exact hlt'.mono fun _ hz ↦ hz.le
    · exact (((isContinuous_def w').mp hw').eventually_eq (heq ▸ hs')).mono
        fun _ hz ↦ (hz.trans heq).le
  obtain ⟨a, ha, haf⟩ := hw.exists_valuation_map_eq hφ (zero_le.trans_lt hsf).ne' hf
  have hab := (key (ha.trans hbs.ge) (hbs ▸ hs')).1
  rw [haf, hb] at hab
  exact hab.not_gt hsf

/-- **A continuous point is determined by its pullback along a map with dense image.** Two
continuous points of `Spv B` with the same pullback along a ring map `φ : A →+* B` with dense
image are equal. -/
theorem IsContinuous.eq_of_comap_eq_of_denseRange {w w' : Spv B} (hw : w.IsContinuous)
    (hw' : w'.IsContinuous) (hφ : DenseRange φ)
    (h : ValuationSpectrum.comap φ w = ValuationSpectrum.comap φ w') : w = w' :=
  ((hw.specializes_of_comap_specializes_of_denseRange hw' hφ (specializes_of_eq h)).antisymm
    (hw'.specializes_of_comap_specializes_of_denseRange hw hφ (specializes_of_eq h.symm))).eq

end TauCeti.ValuationSpectrum
