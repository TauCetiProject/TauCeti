/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Vector-valued cusp limits

This file develops finite-basis convergence and scalar phase untwisting tools used to construct
vector-valued limits at cusps.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open Complex Filter Function UpperHalfPlane
open scoped Manifold

public noncomputable section

/-- In finite dimension, convergence of every coordinate in a basis reconstructs
convergence of the vector.  This is the final topology step after scalar cusp
limits have been obtained in a unitary eigenbasis. -/
theorem tendsto_of_tendsto_basis_repr
    {X V : Type*} {iota : Type*} [Finite iota]
    [NormedAddCommGroup V] [NormedSpace Complex V]
    (b : Module.Basis iota Complex V) {l : Filter X} {F : X -> V} {v : V}
    (h : forall i, Tendsto (fun x => b.repr (F x) i) l
      (nhds (b.repr v i))) :
    Tendsto F l (nhds v) := by
  classical
  let _ : Fintype iota := Fintype.ofFinite iota
  have hs := tendsto_finsetSum Finset.univ fun i _ =>
    (h i).smul_const (b i)
  simpa only [b.sum_repr] using hs

/-- Every unit-modulus scalar has a unique-useful phase representative in the
half-open interval [0,1). This is the phase range needed by the cusp untwist. -/
theorem exists_unit_phase {u : Complex} (hu : norm u = 1) :
    exists beta : Real, 0 <= beta ∧ beta < 1 ∧
      Complex.exp (-(2 * Real.pi * beta) * Complex.I) = u := by
  have hexp : Complex.exp (Complex.arg u * Complex.I) = u := by
    calc
      Complex.exp (Complex.arg u * Complex.I) =
          norm u * Complex.exp (Complex.arg u * Complex.I) := by
            rw [hu]
            simp
      _ = u := Complex.norm_mul_exp_arg_mul_I u
  by_cases harg : Complex.arg u <= 0
  · refine ⟨-Complex.arg u / (2 * Real.pi), ?_, ?_, ?_⟩
    · exact div_nonneg (neg_nonneg.mpr harg)
        (le_of_lt (mul_pos (by norm_num) Real.pi_pos))
    · rw [div_lt_one (mul_pos (by norm_num) Real.pi_pos)]
      linarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
    · convert hexp using 1
      congr 1
      push_cast
      field_simp [Real.pi_ne_zero]
  · have hargpos : 0 < Complex.arg u := lt_of_not_ge harg
    refine ⟨1 - Complex.arg u / (2 * Real.pi), ?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one (mul_pos (by norm_num) Real.pi_pos)]
      linarith [Complex.arg_le_pi u, Real.pi_pos]
    · have hdiv : 0 < Complex.arg u / (2 * Real.pi) :=
        div_pos hargpos (mul_pos (by norm_num) Real.pi_pos)
      linarith
    · have heq :
          -(2 * (Real.pi : Complex) *
              ((1 - Complex.arg u / (2 * Real.pi) : Real) : Complex)) *
              Complex.I =
            Complex.arg u * Complex.I - 2 * Real.pi * Complex.I := by
          push_cast
          field_simp [Real.pi_ne_zero]
          ring
      rw [heq, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      exact hexp

/-- If a periodic scalar twist vanishes at the cusp, undoing a phase of
exponent beta < 1 still tends to zero. The scalar q-expansion supplies one
full unit of decay, while the inverse twist consumes beta. -/
theorem tendsto_zero_of_phase_untwist
    {h beta : Real} (hh : 0 < h) (hbeta : beta < 1)
    {f g : UpperHalfPlane -> Complex}
    (hrel : forall z, f z =
      Complex.exp ((2 * Real.pi * beta / h : Real) *
        (-Complex.I * (z : Complex))) * g z)
    (hgper : Periodic (g.comp UpperHalfPlane.ofComplex) h)
    (hghol : MDiff g) (hgbdd : IsBoundedAtImInfty g)
    (hgzero : IsZeroAtImInfty g) :
    Tendsto f atImInfty (nhds 0) := by
  let a : UpperHalfPlane -> Complex := fun z =>
    Complex.exp ((2 * Real.pi * beta / h : Real) *
      (-Complex.I * (z : Complex)))
  let ebeta : UpperHalfPlane -> Real := fun z =>
    Real.exp ((2 * Real.pi * beta / h) * z.im)
  have hanorm (z : UpperHalfPlane) : norm (a z) = ebeta z := by
    simp [a, ebeta, Complex.norm_exp, mul_re]
  have ha : a =O[atImInfty] ebeta := by
    apply Asymptotics.IsBigO.of_norm_le
    intro z
    rw [hanorm]
  have hg := hgzero.exp_decay_atImInfty hh hgper hghol hgbdd
  have hfg := ha.mul hg
  have hf : f =O[atImInfty] fun z =>
      Real.exp (-(2 * Real.pi * (1 - beta) / h) * z.im) := by
    refine (hfg.congr_left fun z => ?_).congr_right fun z => ?_
    · exact (hrel z).symm
    · simp only [ebeta, ← Real.exp_add]
      congr 1
      ring
  have hc : 0 < 2 * Real.pi * (1 - beta) / h :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sub_pos.mpr hbeta)) hh
  exact hf.trans_tendsto <|
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).comp tendsto_comap

/-- A bounded holomorphic scalar with a nontrivial unit phase under a positive
translation tends to zero at the cusp. -/
theorem tendsto_zero_of_quasiperiodic_phase
    {h beta : Real} (hh : 0 < h) (hbeta0 : 0 < beta) (hbeta1 : beta < 1)
    {f : UpperHalfPlane -> Complex}
    (htrans : forall z, f (h +ᵥ z) =
      Complex.exp (-(2 * Real.pi * beta) * Complex.I) * f z)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    Tendsto f atImInfty (nhds 0) := by
  let d : UpperHalfPlane -> Complex := fun z =>
    Complex.exp ((2 * Real.pi * beta / h : Real) *
      (Complex.I * (z : Complex)))
  let g : UpperHalfPlane -> Complex := fun z => d z * f z
  have hdhol : MDiff d := by
    exact Complex.differentiable_exp.mdifferentiable.comp
      (mdifferentiable_const.mul (mdifferentiable_const.mul mdifferentiable_coe))
  have hghol : MDiff g := hdhol.mul hfhol
  have hgper : Periodic (g.comp UpperHalfPlane.ofComplex) h := fun z => by
    rcases le_or_gt z.im 0 with hz | hz
    · simp [g, d, UpperHalfPlane.ofComplex_apply_of_im_nonpos hz,
        UpperHalfPlane.ofComplex_apply_of_im_nonpos
          (by simpa using hz : (z + h).im <= 0)]
    · have ht := htrans (UpperHalfPlane.ofComplex z)
      change g (UpperHalfPlane.ofComplex (z + h)) =
        g (UpperHalfPlane.ofComplex z)
      rw [← show h +ᵥ UpperHalfPlane.ofComplex z =
          UpperHalfPlane.ofComplex (z + h) by
        apply UpperHalfPlane.ext
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
          UpperHalfPlane.ofComplex_apply_of_im_pos
            (by simpa using hz : 0 < (z + h).im), add_comm]]
      simp only [g, d, ht, UpperHalfPlane.coe_vadd]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      field_simp [hh.ne']
      ring
  have hdtendsto : Tendsto d atImInfty (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : 0 < 2 * Real.pi * beta / h :=
      div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hbeta0) hh
    have hnorm : (fun z => norm (d z)) = fun z : UpperHalfPlane =>
        Real.exp (-(2 * Real.pi * beta / h) * z.im) := by
      funext z
      simp [d, Complex.norm_exp, mul_re]
    rw [hnorm]
    exact
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).comp
          tendsto_comap
  have hgzero : IsZeroAtImInfty g := by
    exact hdtendsto.zero_mul_isBoundedUnder_le hfbdd.isBoundedUnder_le
  refine tendsto_zero_of_phase_untwist hh hbeta1 (g := g) ?_ hgper hghol
    hgzero.isBoundedAtImInfty hgzero
  intro z
  simp only [g, d, ← mul_assoc, ← Complex.exp_add]
  ring_nf
  simp

end

end TauCetiRoadmap.VectorValuedModularFunctions
