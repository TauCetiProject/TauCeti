/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import Mathlib.Analysis.Normed.Field.Ultra

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall

/-!
# Normalization of Berkovich points

A unit `u` with `‖u‖ * ‖u⁻¹‖ ≤ 1` has the value `‖u‖` at every point. No base field is needed
for this normalization.

By `TauCeti.Spectrum.eq_normPoint`, points restrict to the norm on scalars over a
normed field. Conversely, a continuous multiplicative seminorm need only agree with the
norm on *one* scalar of norm strictly between zero and one to define a point. In particular,
over the p-adics one can normalize at p. The completed residue field contains the base
field isometrically and inherits ultrametricity from it. In general the completed residue
field at a point is ultrametric as soon as the point is at most one on the natural numbers.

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

/-- A unit whose norm is multiplicative, in the sense `‖u‖ * ‖u⁻¹‖ ≤ 1`, has the value `‖u‖` at
every point. -/
theorem apply_eq_norm_of_norm_mul_norm_inv_le_one (x : Spectrum A) {u : Aˣ}
    (hu : ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) : x (u : A) = ‖(u : A)‖ := by
  refine (x.apply_le_norm _).antisymm ?_
  have hmul : x (u : A) * x ((u⁻¹ : Aˣ) : A) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpos : 0 < x ((u⁻¹ : Aˣ) : A) :=
    (apply_nonneg x _).lt_of_ne (right_ne_zero_of_mul_eq_one hmul).symm
  refine le_of_mul_le_mul_right ?_ hpos
  rw [hmul]
  exact (mul_le_mul_of_nonneg_left (x.apply_le_norm _) (norm_nonneg _)).trans hu

variable {k : Type*} [NormedField k] [Algebra k A] [IsBoundedSMul k A]

/-- Every point restricts to the given absolute value on scalars. -/
@[simp]
theorem apply_algebraMap (x : Spectrum A) (c : k) : x (algebraMap k A c) = ‖c‖ := by
  simpa using DFunLike.congr_fun (comap (algebraMap k A) isBounded_algebraMap x).eq_normPoint c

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
  obtain ⟨n, m, hl, hr⟩ := exists_pow_lt_zpow_lt_pow (norm_nonneg a) ha hc₀ hc₁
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

variable {A : Type*} [SeminormedCommRing A]

/-- The completed residue field at a point which is at most one on the natural numbers is
ultrametric. -/
theorem isUltrametricDist_residueField_of_forall_natCast_le_one (x : Spectrum A)
    (h : ∀ n : ℕ, x (n : A) ≤ 1) : IsUltrametricDist x.toMulRingSeminorm.ResidueField := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ ?_
  rw [← map_natCast x.toMulRingSeminorm.residueMap, MulRingSeminorm.norm_residueMap,
    coe_toMulRingSeminorm]
  exact h n

variable (k : Type*) [NormedField k] [Algebra k A]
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
  refine x.isUltrametricDist_residueField_of_forall_natCast_le_one fun n ↦ ?_
  rw [← map_natCast (algebraMap k A), apply_algebraMap]
  exact IsUltrametricDist.norm_natCast_le_one k n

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
