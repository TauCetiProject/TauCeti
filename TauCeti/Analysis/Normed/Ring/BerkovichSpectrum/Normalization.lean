/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import Mathlib.Analysis.Normed.Field.Ultra

import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall

/-!
# Normalization of Berkovich points over a valued field

By `TauCeti.Spectrum.eq_normPoint`, points restrict to the norm on scalars over a
normed field. Conversely, a continuous multiplicative seminorm need only agree with the
norm on *one* scalar of norm strictly between zero and one to define a point. In particular,
over the p-adics one can normalize at p. The completed residue field contains the base
field isometrically and inherits ultrametricity from it.

## References

* J. Anschütz, G. Bosco, A.-C. Le Bras, J. E. Rodríguez Camargo and P. Scholze,
  *Analytic de Rham stacks of Fargues–Fontaine curves*, arXiv:2510.15196v2,
  Definition 3.1.5.
-/

public section

open Set Topology

namespace TauCeti.Spectrum

section Ring

variable {A : Type*} [SeminormedRing A]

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
    simpa only [norm_zpow, zpow_neg ‖c‖] using
      (inv_mul_lt_one₀ (zpow_pos hc₀ m)).mpr ((norm_pow_le' a hn₀).trans_lt hl)
  have hval : v (algebraMap k A (c ^ (-m))) = ‖c‖ ^ (-m) := by
    simpa only [MulRingSeminorm.comp_apply, hc] using map_zpow₀ (v.comp (algebraMap k A)) c (-m)
  have heval : v (c ^ (-m) • a ^ n) = (‖c‖ ^ m)⁻¹ * v a ^ n := by
    simp only [Algebra.smul_def, map_mul, hval, map_pow, zpow_neg ‖c‖]
  have hlarge : 1 < v (c ^ (-m) • a ^ n) := by
    rw [heval]
    exact (one_lt_inv_mul₀ (zpow_pos hc₀ m)).mpr hr
  have h := norm_map_lt_one_of_continuousAt_zero (f := v) (fun x n _ ↦ norm_pow x n)
    hv.continuousAt hsmall
  exact hlarge.not_ge ((Real.le_norm_self _).trans h.le)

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

include k in
/-- If a bounded ring map from an algebra over an ultrametric field has dense range,
every point of the target spectrum is nonarchimedean. -/
theorem isNonarchimedean_of_denseRange {B : Type*} [SeminormedRing B] (f : A →+* B)
    (hf : f.IsBounded) (hd : DenseRange f) (x : Spectrum B) : IsNonarchimedean x := by
  intro a b
  refine hd.induction_on₂ ?_ (fun r t ↦ ?_) a b
  · exact isClosed_le (x.continuous.comp (continuous_fst.add continuous_snd))
      ((x.continuous.comp continuous_fst).max (x.continuous.comp continuous_snd))
  · simpa using (comap f hf x).isNonarchimedean k r t

end TauCeti.Spectrum
