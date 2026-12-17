/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Topology.Metrizable.Urysohn

import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall

/-!
# Normalization of Berkovich points over a valued field

By `TauCeti.Spectrum.eq_normPoint`, points restrict to the norm on scalars over a
normed field. Conversely, a continuous multiplicative seminorm need only agree with the
norm on *one* scalar of norm strictly between zero and one to define a point. In particular,
over the p-adics one can normalize at p. The completed residue field contains the base
field isometrically and inherits ultrametricity from it.

Evaluation on a dense family realizes the spectrum as a closed subspace of a product
of real lines. In particular a separable ring has a second countable, hence metrizable,
spectrum.

## References

* J. Anschütz, G. Bosco, A.-C. Le Bras, J. E. Rodríguez Camargo and P. Scholze,
  *Analytic de Rham stacks of Fargues–Fontaine curves*, arXiv:2510.15196v2,
  Definition 3.1.5 and Remark 3.1.6.
-/

public section

open Set Topology

namespace TauCeti.Spectrum

section Ring

variable {A : Type*} [SeminormedRing A]

/-- The topology of the spectrum is already determined by evaluation on a dense family. -/
theorem isClosedEmbedding_eval_of_denseRange {ι : Type*} {u : ι → A} (hu : DenseRange u) :
    IsClosedEmbedding (fun x : Spectrum A ↦ fun i ↦ x (u i)) :=
  (continuous_pi fun i ↦ continuous_eval (u i)).isClosedEmbedding fun x y h ↦
    DFunLike.coe_injective (hu.equalizer x.continuous y.continuous h)

/-- For a separable ring the spectrum embeds into a countable product of real lines. -/
instance [TopologicalSpace.SeparableSpace A] : SecondCountableTopology (Spectrum A) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq A
  exact (isClosedEmbedding_eval_of_denseRange hu).isEmbedding.secondCountableTopology

variable {k : Type*} [NormedField k] [Algebra k A] [IsBoundedSMul k A]

/-- Every point restricts to the given absolute value on scalars. -/
@[simp]
theorem apply_algebraMap (x : Spectrum A) (c : k) : x (algebraMap k A c) = ‖c‖ := by
  have hb : (algebraMap k A).IsBounded :=
    ⟨‖(1 : A)‖, one_pos.trans_le x.one_le_norm_one, fun r ↦ norm_algebraMap_le_norm_one_mul r⟩
  simpa using DFunLike.congr_fun (comap _ hb x).eq_normPoint c

/-- Continuity and normalization at a single topologically nilpotent nonzero scalar
characterize the multiplicative seminorms in the Berkovich spectrum. -/
theorem mem_range_toMulRingSeminorm_iff {c : k} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1)
    {v : MulRingSeminorm A} :
    v ∈ range (toMulRingSeminorm : Spectrum A → MulRingSeminorm A) ↔
      Continuous v ∧ v (algebraMap k A c) = ‖c‖ := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.continuous, x.apply_algebraMap c⟩
  rintro ⟨hv, hc⟩
  refine ⟨⟨v, fun a ↦ ?_⟩, rfl⟩
  by_contra! ha
  -- Separate powers of the two values by the norm of an integral power of c.
  have ha₀ := (norm_nonneg a).trans_lt ha
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc₀ ((div_lt_one ha₀).mpr ha)
  rw [div_pow, div_lt_iff₀' (pow_pos ha₀ _)] at hn
  obtain ⟨m, hl, hr⟩ := exists_zpow_btwn_of_lt_mul hn (pow_pos ha₀ _) hc₀ hc₁
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    exact (hl.trans hr).ne (by simp))
  -- The rescaled element is topologically nilpotent, but its value would exceed one.
  have hsmall : ‖c ^ (-m) • a ^ n‖ < 1 := by
    refine (norm_smul_le _ _).trans_lt ?_
    rw [norm_zpow, zpow_neg, inv_mul_lt_iff₀ (zpow_pos hc₀ _), mul_one]
    exact (norm_pow_le' a hn₀).trans_lt hl
  have hval : v (algebraMap k A (c ^ (-m))) = ‖c‖ ^ (-m) := by
    simpa only [MulRingSeminorm.comp_apply, hc] using map_zpow₀ (v.comp (algebraMap k A)) c (-m)
  have h := norm_map_lt_one_of_continuousAt_zero (f := v) (fun x n _ ↦ norm_pow x n)
    hv.continuousAt hsmall
  rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg v _), Algebra.smul_def, map_mul,
    hval, zpow_neg, map_pow, inv_mul_lt_iff₀ (zpow_pos hc₀ _), mul_one] at h
  exact hr.not_ge h.le

end Ring

variable {A : Type*} [SeminormedCommRing A] (k : Type*) [NormedField k] [Algebra k A]
  [IsBoundedSMul k A]

/-- The structure map of the completed residue field is an isometric embedding. -/
theorem isometry_residueMap_comp_algebraMap (x : Spectrum A) :
    Isometry (x.toMulRingSeminorm.residueMap.comp (algebraMap k A)) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr fun r ↦ by simp

variable [IsUltrametricDist k]

include k in
/-- Over an ultrametric field every completed residue field is ultrametric. -/
theorem isUltrametricDist_residueField (x : Spectrum A) :
    IsUltrametricDist x.toMulRingSeminorm.ResidueField := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
  intro n
  have h := (AddMonoidHomClass.isometry_iff_norm _).mp (x.isometry_residueMap_comp_algebraMap k)
  simpa using (h (n : k)).trans_le (IsUltrametricDist.norm_natCast_le_one k n)

include k in
/-- All points over an ultrametric field satisfy the strong triangle inequality. -/
theorem isNonarchimedean (x : Spectrum A) : IsNonarchimedean x := by
  let := x.isUltrametricDist_residueField k
  intro a b
  simpa only [← map_add, MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm] using
    IsUltrametricDist.norm_add_le_max (x.toMulRingSeminorm.residueMap a)
      (x.toMulRingSeminorm.residueMap b)

end TauCeti.Spectrum
