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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice

/-!
# Successive minima of Hermitian trace lattices

Euclidean transference converts the discriminant–index lower bound for the trace dual
into a length bound for short independent lattice vectors. For a definite Hermitian space of
rank `k` over a CM field of degree `d`, a full lattice `L` has last squared minimum at most
`d * k² * (|disc E|² * q) ^ (1 / d)` in trace coordinates, where `q = [Lᵛ : L ∩ Lᵛ]`.
If `Lᵛ ≤ L` (in particular, if `L` is self-dual), the last minimum is at most `√d * k` times
the root discriminant.

For a frame of any signs and a positive integer `N` in the different, the same transference
applied to the dual length bound `√2 λ(V) / N` bounds every minimum of the frame lattice by
`d * k * N / (√2 λ(V))`, where `λ(V)` is the first minimum
(`successiveMin_map_traceCoords_lattice_le`). In general a lower bound `ρ` on nonzero dual
vectors bounds every minimum by `d * k / ρ` (`successiveMin_map_traceCoords_le_of_le_norm_dual`).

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

/-- Let `L` be a full lattice in `E^n` such that nonzero vectors of the Euclidean dual of its
trace-coordinate image have length at least `ρ > 0`. Then every successive minimum of the
trace-coordinate image of `L` is at most `[E : ℚ] · n / ρ`, where `n` is the rank. -/
theorem successiveMin_map_traceCoords_le_of_le_norm_dual {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (L : Submodule ℤ (ι → E)) [L.IsFullLattice ℚ] {ρ : ℝ}
    (hρ : 0 < ρ)
    (hdual : ∀ u ∈ ZLattice.dual (L.map (V.traceCoords.restrictScalars ℤ)), u ≠ 0 → ρ ≤ ‖u‖)
    (i : Fin (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)))) :
    ZLattice.successiveMin (L.map (V.traceCoords.restrictScalars ℤ))
      (ConvexBody.closedUnitBall _) i ≤ finrank ℚ E * Fintype.card ι / ρ := by
  set A := L.map (V.traceCoords.restrictScalars ℤ)
  let K := ConvexBody.closedUnitBall (EuclideanSpace ℂ (ι × InfinitePlace E))
  have hK : 0 ∈ interior (K : Set (EuclideanSpace ℂ (ι × InfinitePlace E))) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  have hm := V.two_le_finrank_euclideanSpace i.pos
  have hlower : ρ ≤ ZLattice.successiveMin (ZLattice.dual A) K ⟨0, by omega⟩ :=
    ZLattice.le_firstMinimum_of_forall_le_norm _ (by omega) hdual
  have hmono := ZLattice.monotone_successiveMin A hK
    (Fin.le_def.mpr (by simp only; omega) :
      i ≤ ⟨finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) - 1, by omega⟩)
  have htrans := (mul_le_mul_of_nonneg_left hlower (ZLattice.successiveMin_nonneg A K _)).trans
    (ZLattice.successiveMin_last_mul_successiveMin_dual_zero_le_finrank A hm)
  refine hmono.trans (((le_div_iff₀ hρ).mpr htrans).trans (le_of_eq ?_))
  rw [V.finrank_euclideanSpace_eq_finrank_mul_card, Nat.cast_mul]

/-- If a positive integer `N` lies in the different of `E`, every successive minimum of the
trace-coordinate image of `Λ_V` is at most `[E : ℚ] · n · N / (√2 λ(V))`, where `n` is the rank. -/
theorem successiveMin_map_traceCoords_lattice_le {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (i : Fin (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)))) :
    ZLattice.successiveMin ((V.lattice.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ))
      (ConvexBody.closedUnitBall _) i ≤
      finrank ℚ E * Fintype.card ι * N / (√2 * V.firstMinimum) := by
  have := V.firstMinimum_pos
  have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  refine (V.successiveMin_map_traceCoords_le_of_le_norm_dual _ (by positivity)
    (fun u hu hu₀ ↦ V.le_norm_of_mem_dual_map_traceCoords_lattice hNd hu hu₀) i).trans_eq ?_
  field_simp

end TauCeti.FramedHermitianSpace
