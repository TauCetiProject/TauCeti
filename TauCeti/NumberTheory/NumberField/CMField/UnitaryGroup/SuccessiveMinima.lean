/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalDual
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.LastMinimum

/-!
# Successive minima of definite Hermitian trace lattices

Euclidean transference converts the discriminant–index lower bound for the trace dual
into a length bound for short independent lattice vectors. For a Hermitian space of rank
`k` over a CM field of degree `d`, a full lattice `L` has last squared minimum at most
`d * k² * (|disc E|² * q) ^ (1 / d)` in trace coordinates, where `q = [Lᵛ : L ∩ Lᵛ]`.
If `Lᵛ ≤ L` (in particular, if `L` is self-dual), the last minimum is at most `√d * k` times
the root discriminant.

This is the transference step of the short-basis argument, also used in
`New.Space.exists_short_basis_stdSpace` in `Lib/Adelic/Reduction/FirstMinimumShortBases.lean`
of [lsernau/grh-lean at `72fead1`][short-proof]. We use the existing Gaussian transference
bound for the last minimum.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open Module NumberField
open scoped RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The real dimension `[E : ℚ] · k` of the Euclidean space of a frame of any signs is at least two
once it is positive, since a CM field has degree at least two. -/
theorem two_le_finrank_euclideanSpace {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (h : 0 < finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E))) :
    2 ≤ finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) := by
  rw [V.finrank_euclideanSpace_eq_finrank_mul_card] at h ⊢
  have hd : 2 ≤ finrank ℚ E := by
    have hp : 0 < finrank ℚ E := finrank_pos
    rw [IsTotallyComplex.finrank E] at hp ⊢
    omega
  exact hd.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h))

/-- For a full lattice in a definite Hermitian space over a CM field, every squared Euclidean
minimum in trace coordinates is at most `[E : ℚ] * k² * (|disc E|² * q) ^ (1 / [E : ℚ])`,
where `k` is the Hermitian rank and `q = [Lᵛ : L ∩ Lᵛ]`. In the integral case `q = [Lᵛ : L]`. -/
theorem successiveMin_traceCoords_sq_le_discr_relIndex
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ]
    (i : Fin (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)))) :
    ZLattice.successiveMin ((L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ))
      (ConvexBody.closedUnitBall _) i ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
        ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
          ((finrank ℚ E : ℝ)⁻¹) := by
  let B := L.restrictScalars ℤ
  set A := B.map (V.traceCoords.restrictScalars ℤ)
  have hdimEq := V.finrank_euclideanSpace_eq_finrank_mul_card
  let d : ℝ := finrank ℚ E
  let q : ℝ := (discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup
  have hd : 0 < d := Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := E))
  have hq₀ : 0 < q := V.discr_sq_mul_relIndex_gramDual_pos L
  let n := finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E))
  have hn : 2 ≤ n := V.two_le_finrank_euclideanSpace i.pos
  let K := ConvexBody.closedUnitBall (EuclideanSpace ℂ (ι × InfinitePlace E))
  -- Apply transference after converting the dual's squared length bound to a minimum.
  have hlower : √(d * q ^ (-d⁻¹)) ≤ ZLattice.successiveMin (ZLattice.dual A) K ⟨0, by omega⟩ :=
    ZLattice.le_firstMinimum_of_forall_le_norm _ (by omega) fun x hx hx₀ ↦
      (Real.sqrt_le_left (norm_nonneg x)).mpr <|
        V.finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_norm_sq_of_mem_dual L
          (Submodule.IsFullLattice.span_eq_top (M := B)) hx₀ hx
  have hi : i ≤ (⟨n - 1, by omega⟩ : Fin n) := Fin.le_def.mpr (by
    simpa only [Fin.val_mk, n, Nat.pred_eq_sub_one] using Nat.le_pred_of_lt i.isLt)
  have hm := ZLattice.monotone_successiveMin A
    (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall) hi
  have htrans := ZLattice.successiveMin_last_mul_successiveMin_dual_zero_le_finrank A hn
  have hp := mul_le_mul hm hlower (Real.sqrt_nonneg _) (ZLattice.successiveMin_nonneg A K _)
  have hs : (ZLattice.successiveMin A K i * √(d * q ^ (-d⁻¹))) ^ 2 ≤
      (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (ZLattice.successiveMin_nonneg A K i) (Real.sqrt_nonneg _))
      (hp.trans htrans) 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hd.le (Real.rpow_nonneg hq₀.le _)),
    hdimEq, Nat.cast_mul, Real.rpow_neg hq₀.le] at hs
  have hb : 0 < q ^ d⁻¹ := Real.rpow_pos_of_pos hq₀ _
  have hh := (le_div_iff₀ hd).mpr ((div_le_iff₀ hb).mp (by
    simpa only [div_eq_mul_inv, mul_assoc] using hs :
      ZLattice.successiveMin A K i ^ 2 * d / q ^ d⁻¹ ≤ (d * (Fintype.card ι : ℝ)) ^ 2))
  calc
    _ ≤ (d * (Fintype.card ι : ℝ)) ^ 2 * q ^ d⁻¹ / d := hh
    _ = _ := by
      rw [eq_comm, eq_div_iff hd.ne']
      ring

/-- If a full lattice contains its Hermitian dual, the squared trace-coordinate minima are
bounded by `[E : ℚ] * k² * rd(E)²`, since `[Lᵛ : L ∩ Lᵛ] = 1`. -/
theorem successiveMin_traceCoords_sq_le_rootDiscr_of_gramDual_le
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] (hdual : V.gramDual L ≤ L)
    (i : Fin (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)))) :
    ZLattice.successiveMin ((L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ))
      (ConvexBody.closedUnitBall _) i ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 * rootDiscr E ^ 2 := by
  have h := V.successiveMin_traceCoords_sq_le_discr_relIndex L i
  have hindex := AddSubgroup.relIndex_eq_one.mpr (Submodule.toAddSubgroup_mono hdual)
  simp only [hindex, Nat.cast_one, mul_one] at h
  have hroot : rootDiscr E ^ 2 = (((discr E).natAbs : ℝ) ^ 2) ^ (finrank ℚ E : ℝ)⁻¹ := by
    rw [rootDiscr_def, Int.abs_eq_natAbs, Int.cast_natCast,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _) _ 2,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _) 2, mul_comm]
  simpa only [hroot, Nat.cast_pow] using h

end TauCeti.FramedHermitianSpace
