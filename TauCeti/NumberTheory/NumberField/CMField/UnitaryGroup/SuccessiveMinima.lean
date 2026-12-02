/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.LastMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalDual

/-!
# Successive minima of definite Hermitian trace lattices

Euclidean transference converts the discriminant–index lower bound for the trace dual
into a length bound for short independent lattice vectors. For a Hermitian space of rank
`k` over a CM field of degree `d`, a full lattice `L` has last squared minimum at most
`d * k² * (|disc E|² * q) ^ (1 / d)` in trace coordinates, where `q = [Lᵛ : L ∩ Lᵛ]`,
provided the Euclidean dimension is at least three. In particular, for a self-dual lattice
the last minimum is at most `√d * k` times the root discriminant.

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

/-- The Hermitian dual lies in the trace dual, since the trace of an algebraic integer is an
integer. Neither integrality nor fullness of the original submodule is needed. -/
theorem gramDual_le_traceForm_dualSubmodule (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) :
    (V.gramDual L).restrictScalars ℤ ≤ V.traceForm.dualSubmodule (L.restrictScalars ℤ) := by
  intro x hx
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  obtain ⟨z, hz⟩ := (V.mem_gramDual_iff L x).mp hx y hy
  have hz' : IsIntegral ℤ (V.gramForm x y) := hz ▸ z.property
  simpa only [V.traceForm_apply, ← V.gramForm_apply, Submodule.mem_one] using
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hz')

/-- The trace-coordinate images of a rational basis of a definite Hermitian space form a real
basis of its Euclidean space. Their Gram matrix is the rational trace matrix with scalars extended
from `ℚ` to `ℝ`. -/
noncomputable def traceCoordsBasis (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {κ : Type*} [Fintype κ] (b : Basis κ ℚ (ι → E)) :
    Basis κ ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) := by
  classical
  refine Basis.mk (v := V.traceCoords ∘ b) ?_ ?_
  · apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
    have heq : Matrix.gram ℝ (V.traceCoords ∘ b) =
        (algebraMap ℚ ℝ).mapMatrix (LinearMap.BilinForm.toMatrix b V.traceForm) := by
      ext i j
      simp only [Matrix.gram, Matrix.of_apply, Function.comp_apply, V.inner_traceCoords,
        RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply,
        V.traceForm_apply]
      rfl
    rw [heq, ← RingHom.map_det]
    exact (map_ne_zero (algebraMap ℚ ℝ)).mpr
      ((LinearMap.nondegenerate_iff_det_ne_zero b).mp V.nondegenerate_traceForm)
  · let S := Submodule.span ℝ (Set.range (V.traceCoords ∘ b))
    have htop : ⊤ ≤ (S.restrictScalars ℚ).comap V.traceCoords := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self i)
    have hd : Dense (Set.range V.traceCoords) := V.denseRange_traceCoords
    have hS : Dense (S : Set (EuclideanSpace ℂ (ι × InfinitePlace E))) :=
      hd.mono <| Set.range_subset_iff.mpr fun x ↦ htop (Submodule.mem_top (x := x))
    exact (SetLike.coe_injective (S.isClosed_of_finiteDimensional.dense_iff.mp hS)).ge

/-- The underlying vectors of the real basis are the trace coordinates of the original basis. -/
@[simp] theorem traceCoordsBasis_apply (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {κ : Type*} [Fintype κ] (b : Basis κ ℚ (ι → E)) (i : κ) :
    V.traceCoordsBasis b i = V.traceCoords (b i) := by
  rw [traceCoordsBasis, Basis.coe_mk]
  rfl

/-- In trace coordinates a full rational lattice is the integer span of a real basis. -/
theorem map_traceCoords_eq_span_basis (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {L : Submodule ℤ (ι → E)} [L.IsFullLattice ℚ] {κ : Type*} [Fintype κ] (b : Basis κ ℤ L) :
    L.map (V.traceCoords.restrictScalars ℤ) =
      Submodule.span ℤ (Set.range (V.traceCoordsBasis (b.extendOfIsFullLattice ℚ))) := by
  conv_lhs => rw [← b.span_range_extendOfIsFullLattice (K := ℚ)]
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  ext j
  simp only [Function.comp_apply, LinearMap.restrictScalars_apply, traceCoordsBasis_apply]

/-- For a full lattice `L`, the intersection with its Hermitian dual `Lᵛ` has finite index in
`Lᵛ`: the latter is contained in the trace dual, itself a full rational lattice. -/
theorem relIndex_gramDual_ne_zero (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) [(L.restrictScalars ℤ).IsFullLattice ℚ] :
    L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup ≠ 0 := by
  let B := L.restrictScalars ℤ
  let D := V.traceForm.dualSubmodule B
  have : Module.Free ℤ B := Submodule.IsLattice.free ℚ B
  have : D.IsFullLattice ℚ :=
    V.traceForm.isFullLattice_dualSubmodule V.nondegenerate_traceForm B
  have hidx : B.toAddSubgroup.relIndex D.toAddSubgroup ≠ 0 :=
    Submodule.IsFullLattice.relIndex_ne_zero (N := B) (M := D)
  have hle : ((V.gramDual L).restrictScalars ℤ).toAddSubgroup ≤ D.toAddSubgroup :=
    Submodule.toAddSubgroup_mono (V.gramDual_le_traceForm_dualSubmodule L)
  exact mt (AddSubgroup.relIndex_eq_zero_of_le_right hle) hidx

/-- For a full lattice in a definite Hermitian space over a CM field, every squared Euclidean
minimum in trace coordinates is at most `[E : ℚ] * k² * (|disc E|² * q) ^ (1 / [E : ℚ])`,
where `k` is the Hermitian rank and `q = [Lᵛ : L ∩ Lᵛ]`. This uses last-minimum transference in
real dimension at least three. In the integral case `q = [Lᵛ : L]`. -/
theorem successiveMin_traceCoords_sq_le_discriminant_index
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] (hdim : 3 ≤ finrank ℚ E * Fintype.card ι)
    (i : Fin (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)))) :
    let A := (L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ)
    ZLattice.successiveMin A (ConvexBody.closedUnitBall _) i ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
        ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
          ((finrank ℚ E : ℝ)⁻¹) := by
  intro A
  let B := L.restrictScalars ℤ
  have : Module.Free ℤ B := Submodule.IsLattice.free ℚ B
  have : Module.Finite ℤ B := Submodule.IsLattice.finite ℚ B
  let b := Free.chooseBasis ℤ B
  have hA : A = _ := V.map_traceCoords_eq_span_basis b
  let : DiscreteTopology A := by rw [hA]; infer_instance
  let : IsZLattice ℝ A := ⟨hA.symm ▸ ZSpan.span_top _⟩
  have hdimEq : finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) =
      finrank ℚ E * Fintype.card ι := by
    rw [finrank_eq_card_basis (V.traceCoordsBasis (b.extendOfIsFullLattice ℚ)),
      ← finrank_eq_card_basis (b.extendOfIsFullLattice ℚ), Module.finrank_pi_fintype]
    simp [mul_comm]
  let d : ℝ := finrank ℚ E
  let q : ℝ := (discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup
  have hd : 0 < d := Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := E))
  have hq₀ : 0 < q := mul_pos
    (pow_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero E))) _)
    (Nat.cast_pos.mpr (V.relIndex_gramDual_ne_zero L).bot_lt)
  let n := finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E))
  have hn : 3 ≤ n := by simpa only [n, hdimEq] using hdim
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

/-- For a Hermitian self-dual lattice, the squared trace-coordinate minima are bounded by
`[E : ℚ] * k² * rd(E)²`, with no ideal-index factor. -/
theorem successiveMin_traceCoords_sq_le_rootDiscr_of_gramDual_eq
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] (hdual : V.gramDual L = L)
    (hdim : 3 ≤ finrank ℚ E * Fintype.card ι)
    (i : Fin (finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)))) :
    let A := (L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ)
    ZLattice.successiveMin A (ConvexBody.closedUnitBall _) i ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 * rootDiscr E ^ 2 := by
  have h := V.successiveMin_traceCoords_sq_le_discriminant_index L hdim i
  simp only [hdual, AddSubgroup.relIndex_self, Nat.cast_one, mul_one] at h
  have hroot : rootDiscr E ^ 2 = (((discr E).natAbs : ℝ) ^ 2) ^ (finrank ℚ E : ℝ)⁻¹ := by
    rw [rootDiscr_def, Int.abs_eq_natAbs, Int.cast_natCast,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _) _ 2,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _) 2, mul_comm]
  simpa only [hroot, Nat.cast_pow] using h

end TauCeti.FramedHermitianSpace
