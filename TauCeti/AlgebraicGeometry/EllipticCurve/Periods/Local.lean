/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.InfinitePlace
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Integral
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Conjugation

/-!
# Local periods at infinite places

The local period of an elliptic Weierstrass equation is the number of real components times
the least positive real period at a real place. At a complex place it is twice the covolume
of the period lattice, with one contribution per pair of conjugate embeddings.

At real places this is the period integral by
`WeierstrassCurve.realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod`.
The product of the local periods scales by the absolute field norm of the scaling factor
of a change of variables. This is the archimedean transformation law used to define the
global period independently of the Weierstrass equation.
-/

public section

open NumberField
open scoped BigOperators ComplexConjugate

namespace WeierstrassCurve

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

open scoped Classical in
/-- The local period of the invariant differential of `W` at the infinite place `v`. -/
noncomputable def localPeriod (v : InfinitePlace K) : ℝ :=
  if hv : v.IsReal then
    (W.map (v.embedding_of_isReal hv)).realComponentCount *
      (W.map v.embedding).periodLattice.leastPositiveRealPeriod
  else 2 * ZLattice.covolume (W.map v.embedding).periodLattice

/-- At a real place the local period is the number of real components times the least
positive real period. -/
theorem localPeriod_of_isReal {v : InfinitePlace K} (hv : v.IsReal) :
    W.localPeriod v = (W.map (v.embedding_of_isReal hv)).realComponentCount *
      (W.map v.embedding).periodLattice.leastPositiveRealPeriod := by
  rw [localPeriod, dite_eq_left hv]

/-- At a complex place the local period is twice the covolume of the period lattice. -/
theorem localPeriod_of_isComplex {v : InfinitePlace K} (hv : v.IsComplex) :
    W.localPeriod v = 2 * ZLattice.covolume (W.map v.embedding).periodLattice := by
  rw [localPeriod, dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hv)]

/-- At a real place the lattice formula agrees with the real period integral. -/
theorem localPeriod_eq_realPeriod {v : InfinitePlace K} (hv : v.IsReal) :
    W.localPeriod v = (W.map (v.embedding_of_isReal hv)).realPeriod := by
  rw [W.localPeriod_of_isReal hv, realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod]
  -- Congruence transports the ellipticity instance along the change of coefficient map.
  congr 3
  exact W.map_embedding_of_isReal hv

/-- At a complex place either representative embedding computes the same local period. -/
theorem localPeriod_mk_of_isComplex {σ : K →+* ℂ} (hσ : (InfinitePlace.mk σ).IsComplex) :
    W.localPeriod (InfinitePlace.mk σ) = 2 * ZLattice.covolume (W.map σ).periodLattice := by
  rw [W.localPeriod_of_isComplex hσ]
  rcases InfinitePlace.embedding_mk_eq σ with h | h
  · rw [h]
  · have hσ' : ComplexEmbedding.conjugate σ = (starRingEnd ℂ).comp σ :=
      RingHom.ext (ComplexEmbedding.conjugate_coe_eq σ)
    rw [h, hσ']
    simpa only [map_map] using
      congrArg (2 * ·) (covolume_periodLattice_map_conj (E := W.map σ))

/-- Twice the oriented area of a period parallelogram gives the local period at a complex
place. -/
theorem localPeriod_eq_two_mul_im_of_lattice_eq {v : InfinitePlace K} (hv : v.IsComplex)
    {L : PeriodPair} (hL : (W.map v.embedding).periodLattice = L.lattice)
    (h : 0 ≤ (L.ω₂ / L.ω₁).im) :
    W.localPeriod v = 2 * (conj L.ω₁ * L.ω₂).im := by
  rw [W.localPeriod_of_isComplex hv, hL, L.covolume_lattice, abs_of_nonneg]
  rw [Complex.div_im, ← sub_div] at h
  have hpos := Complex.normSq_pos.mpr L.ω₁_ne_zero
  have harea := ((div_nonneg_iff.mp h).resolve_right (fun h' ↦ hpos.not_ge h'.2)).1
  simpa [Complex.mul_im, mul_comm, sub_eq_add_neg, add_comm] using harea

/-- The local period of an elliptic equation is positive at every infinite place. -/
theorem localPeriod_pos (v : InfinitePlace K) : 0 < W.localPeriod v := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [W.localPeriod_eq_realPeriod hv]
    exact realPeriod_pos _
  · rw [W.localPeriod_of_isComplex hv]
    exact mul_pos (by norm_num) (ZLattice.covolume_pos (W.map v.embedding).periodLattice)

/-- At the infinite place of `ℚ` the local period is the real period of the real base change. -/
@[simp]
theorem localPeriod_rat (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : InfinitePlace ℚ) :
    W.localPeriod v = (W.baseChange ℝ).realPeriod := by
  have hv : v.IsReal := Subsingleton.elim Rat.infinitePlace v ▸ Rat.isReal_infinitePlace
  rw [W.localPeriod_eq_realPeriod hv, baseChange,
    Subsingleton.elim (v.embedding_of_isReal hv) (algebraMap ℚ ℝ)]

/-- At a real place a change of variables scales the local period by the absolute value of
the real image of the scaling factor. -/
theorem localPeriod_smul_of_isReal (C : VariableChange K) {v : InfinitePlace K} (hv : v.IsReal) :
    (C • W).localPeriod v = |v.embedding_of_isReal hv C.u| * W.localPeriod v := by
  rw [localPeriod_eq_realPeriod _ hv, W.localPeriod_eq_realPeriod hv, ← map_variableChange]
  simp

/-- At a complex place a change of variables scales the local period by the squared norm of
the complex image of the scaling factor. -/
theorem localPeriod_smul_of_isComplex (C : VariableChange K) {v : InfinitePlace K}
    (hv : v.IsComplex) :
    (C • W).localPeriod v = ‖v.embedding C.u‖ ^ 2 * W.localPeriod v := by
  have hcov := covolume_variableChange_periodLattice (E := W.map v.embedding) (C.map v.embedding)
  rw [localPeriod_of_isComplex _ hv, W.localPeriod_of_isComplex hv]
  simp only [map_variableChange, VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass] at hcov
  rw [hcov]
  ring

/-- A change of variables scales the local period by the absolute value of the scaling factor
raised to the multiplicity of the place. -/
theorem localPeriod_smul (C : VariableChange K) (v : InfinitePlace K) :
    (C • W).localPeriod v = v (C.u : K) ^ v.mult * W.localPeriod v := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [W.localPeriod_smul_of_isReal C hv, hv.mult_eq_one, pow_one,
      ← v.norm_embedding_of_isReal hv, Real.norm_eq_abs]
  · rw [W.localPeriod_smul_of_isComplex C hv, hv.mult_eq_two, v.norm_embedding_eq]

/-- The archimedean product of local periods scales by the absolute field norm of the scaling
factor of a change of variables. -/
theorem prod_localPeriod_smul [NumberField K] (C : VariableChange K) :
    ∏ v : InfinitePlace K, (C • W).localPeriod v =
      |(Algebra.norm ℚ (C.u : K) : ℝ)| * ∏ v : InfinitePlace K, W.localPeriod v := by
  simp_rw [W.localPeriod_smul C, Finset.prod_mul_distrib, InfinitePlace.prod_eq_abs_norm,
    Rat.cast_abs]

end WeierstrassCurve
